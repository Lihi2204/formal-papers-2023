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

public import PaperLib.Algebra.LieSuperalgebra.ChevalleyEilenbergAlgebra
public import PaperLib.Algebra.LieSuperalgebra.ExteriorPairing
public import PaperLib.Algebra.LieSuperalgebra.ExteriorSchouten
public import Papers.arxiv_2306_17409.CoboundaryCohomology
public import Papers.arxiv_2306_17409.DualCoboundaryExamples
public import Papers.arxiv_2306_17409.TypeOneLieAlgebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Type [2] 4-Dimensional Lie Algebra, Schouten Classification, and Dual Complex

This module formalizes Example 4.2 (`lines 1617–1746`) in Section 4 of Kentaro Mikami, Tadayoshi
Mizutani, and Hajime Sato, *Poisson-like cohomologies associated with some Lie superalgebras*
(`arXiv:2306.17409v1`), under standard Lean axioms:

1. **Type [2] Lie algebra and Erratum #2**: constructs `TypeTwoLieAlgebra a` (`[y_1, y_4] = a y_1`,
   `[y_2, y_4] = y_2`, `[y_3, y_4] = y_2 + y_3`), refutes `d z_3 = -z_{34}` on the misprinted
   bracket `[y_3, y_4] = y_1 + y_2` (`TypeTwoMisprintedLieAlgebra a`), and computes `d`.
2. **Schouten half-bracket, Erratum #3, and 5-case classification**: proves `(1 / 2) • [π, π]_S`,
   exhibits the factor-of-`2` counterexample at `C = ![0, 0, 0, 0, 0, 1]`, and classifies
   `[π, π]_S = 0` into the five exact branches (`schoutenBracket_typeTwoBivector_eq_zero_iff`).
3. **Case 1 explicit operators and Cases 2–5 `(d, δ_π)` commutation**: computes `π * π`, `d_π`,
   `δ_π`, `δ_π ∘ₗ δ_π = 0`, `d ∘ₗ δ_π`, and `δ_π ∘ₗ d` in Case 1 (`a = -1, C_3 = C_6 = 0`),
   proves commutation and non-triviality in Case 4, and proves non-commutation in Cases 2, 3, 5.

## Main declarations

- `Papers.arxiv_2306_17409.TypeTwoLieAlgebra`, `Papers.arxiv_2306_17409.typeTwoBasis`,
  `Papers.arxiv_2306_17409.lie_typeTwoBasis`,
  `Papers.arxiv_2306_17409.TypeTwoMisprintedLieAlgebra`,
  `Papers.arxiv_2306_17409.typeTwo_bracket_typo_counterexample`,
  `Papers.arxiv_2306_17409.typeTwoY`, `Papers.arxiv_2306_17409.typeTwoZ`,
  `Papers.arxiv_2306_17409.diff_typeTwoZ`, `Papers.arxiv_2306_17409.diff_typeTwo_basis2`..`3`,
  `Papers.arxiv_2306_17409.diff_typeTwo_z1234`, `Papers.arxiv_2306_17409.typeTwoBivector`,
  `Papers.arxiv_2306_17409.half_schoutenBracket_typeTwoBivector`,
  `Papers.arxiv_2306_17409.typeTwo_schouten_factor_two_counterexample`,
  `Papers.arxiv_2306_17409.schoutenBracket_typeTwoBivector_eq_zero_iff_eqns`,
  `Papers.arxiv_2306_17409.schoutenBracket_typeTwoBivector_eq_zero_iff`,
  `Papers.arxiv_2306_17409.typeTwoCase1PoissonBivector`,
  `Papers.arxiv_2306_17409.typeTwoCase1PoissonBivector_mul_self`,
  `Papers.arxiv_2306_17409.coboundaryOp_typeTwoCase1_on_basis0`..`2`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_typeTwoCase1_on_basis1`..`3`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_typeTwoCase1_comp_self`,
  `Papers.arxiv_2306_17409.diff_comp_dualCoboundaryOp_typeTwoCase1_on_basis1`..`3`,
  `Papers.arxiv_2306_17409.dualCoboundaryOp_comp_diff_typeTwoCase1_on_basis1`..`3`,
  `Papers.arxiv_2306_17409.typeTwoCase1_noncomm_of_ne_zero`,
  `Papers.arxiv_2306_17409.typeTwoCase4_comm`, `Papers.arxiv_2306_17409.typeTwoCase4_ne_zero`,
  `Papers.arxiv_2306_17409.typeTwoCase2_noncomm`..`5_noncomm`.

## Source correspondence & errata

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`, Section 4,
  Example 4.2, `lines 1617–1746`):
  - **Line 1620 (`[y_3, y_4] = y_1 + y_2` typo)**: yields `d z_3 = 0` and
    `d z_1 = -a z_{14} - z_{34}`, contradicting `d z_1 = -a z_{14}`, `d z_2 = -z_{24} - z_{34}`,
    `d z_3 = -z_{34}` on lines 1625–1626; formalized in `TypeTwoLieAlgebra` (`[y_3, y_4] =
    y_2 + y_3`) and refuted on `TypeTwoMisprintedLieAlgebra` in
    `typeTwo_bracket_typo_counterexample`.
  - **Lines 1654–1661 (`[π, π]_S` factor of `2`)**: displays `(1 / 2) • [π, π]_S` as `[π, π]_S`
    (e.g., `[y_{34}, y_{34}]_S = 2 y_{234}`); refuted at `C = ![0, 0, 0, 0, 0, 1]` in
    `typeTwo_schouten_factor_two_counterexample` and proved in
    `half_schoutenBracket_typeTwoBivector`.
-/

public section

open scoped DirectSum ExteriorAlgebra Matrix

namespace Papers.arxiv_2306_17409

/-! ### 1. The 4-dimensional Type [2] Lie algebra and Erratum #2 -/

section TypeTwoCarrier

/-- The 4-dimensional real Lie algebra of Type [2] with parameter `a : ℝ`, spanned by
`y_1, y_2, y_3, y_4` with nonzero brackets `[y_1, y_4] = a y_1`, `[y_2, y_4] = y_2`, and
`[y_3, y_4] = y_2 + y_3`. -/
@[ext]
structure TypeTwoLieAlgebra (a : ℝ) where
  /-- Coordinates `(x_1, x_2, x_3, x_4)` in the standard basis `(y_1, y_2, y_3, y_4)`. -/
  coords : Fin 4 → ℝ

namespace TypeTwoLieAlgebra

variable {a : ℝ}

instance instZero : Zero (TypeTwoLieAlgebra a) := ⟨⟨0⟩⟩
instance instAdd : Add (TypeTwoLieAlgebra a) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg (TypeTwoLieAlgebra a) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance instSub : Sub (TypeTwoLieAlgebra a) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance instSMulReal : SMul ℝ (TypeTwoLieAlgebra a) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

@[simp, grind =] theorem zero_coords : (0 : TypeTwoLieAlgebra a).coords = 0 := by rfl
@[simp, grind =] theorem add_coords (x y : TypeTwoLieAlgebra a) :
    (x + y).coords = x.coords + y.coords := by rfl
@[simp, grind =] theorem neg_coords (x : TypeTwoLieAlgebra a) : (-x).coords = -x.coords := by rfl
@[simp, grind =] theorem sub_coords (x y : TypeTwoLieAlgebra a) :
    (x - y).coords = x.coords - y.coords := by rfl
@[simp, grind =] theorem smul_coords (r : ℝ) (x : TypeTwoLieAlgebra a) :
    (r • x).coords = r • x.coords := by rfl

instance instAddCommGroup : AddCommGroup (TypeTwoLieAlgebra a) where
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add x := by ext i; exact zero_add (x.coords i)
  add_zero x := by ext i; exact add_zero (x.coords i)
  nsmul n x := ⟨n • x.coords⟩; nsmul_zero x := by ext i; exact zero_nsmul (x.coords i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.coords i) n
  zsmul n x := ⟨n • x.coords⟩; zsmul_zero' x := by ext i; exact zero_zsmul (x.coords i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x.coords i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x.coords i)
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

instance instModule : Module ℝ (TypeTwoLieAlgebra a) where
  one_smul x := by ext i; exact one_smul ℝ (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  zero_smul x := by ext i; exact zero_smul ℝ (x.coords i)
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)

instance instBracket : Bracket (TypeTwoLieAlgebra a) (TypeTwoLieAlgebra a) where
  bracket x z := ⟨![a * (x.coords 0 * z.coords 3 - x.coords 3 * z.coords 0),
    (x.coords 1 * z.coords 3 - x.coords 3 * z.coords 1) +
      (x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2),
    x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2, 0]⟩

theorem lie_def (x z : TypeTwoLieAlgebra a) :
    ⁅x, z⁆ = ⟨![a * (x.coords 0 * z.coords 3 - x.coords 3 * z.coords 0),
      (x.coords 1 * z.coords 3 - x.coords 3 * z.coords 1) +
        (x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2),
      x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2, 0]⟩ := by rfl

@[simp, grind =] theorem lie_coords (x z : TypeTwoLieAlgebra a) :
    ⁅x, z⁆.coords = ![a * (x.coords 0 * z.coords 3 - x.coords 3 * z.coords 0),
      (x.coords 1 * z.coords 3 - x.coords 3 * z.coords 1) +
        (x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2),
      x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2, 0] := by rfl

instance instLieRing : LieRing (TypeTwoLieAlgebra a) where
  add_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_self _ := by ext i; fin_cases i <;> simp [-mul_eq_zero] <;> ring
  leibniz_lie _ _ _ := by ext i; fin_cases i <;> simp [-mul_eq_zero] <;> ring

instance instLieAlgebra : LieAlgebra ℝ (TypeTwoLieAlgebra a) where
  lie_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- Coordinate `ℝ`-linear equivalence `TypeTwoLieAlgebra a ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
def equivFun : TypeTwoLieAlgebra a ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := coords; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem equivFun_apply (x : TypeTwoLieAlgebra a) :
    equivFun x = x.coords := by rfl
@[simp, grind =] theorem equivFun_symm_apply (a : ℝ) (v : Fin 4 → ℝ) :
    (equivFun.symm v : TypeTwoLieAlgebra a).coords = v := by rfl

end TypeTwoLieAlgebra

/-- The standard basis `(y_1, y_2, y_3, y_4)` of `TypeTwoLieAlgebra a`, indexed by `Fin 4`. -/
noncomputable def typeTwoBasis (a : ℝ) : Module.Basis (Fin 4) ℝ (TypeTwoLieAlgebra a) :=
  (Pi.basisFun ℝ (Fin 4)).map TypeTwoLieAlgebra.equivFun.symm

theorem typeTwoBasis_def (a : ℝ) :
    typeTwoBasis a = (Pi.basisFun ℝ (Fin 4)).map TypeTwoLieAlgebra.equivFun.symm := by rfl
@[simp, grind =] theorem typeTwoBasis_coords (a : ℝ) (i : Fin 4) :
    (typeTwoBasis a i).coords = Pi.single i 1 := by simp [typeTwoBasis]
@[simp, grind =] theorem typeTwoBasis_repr_apply (a : ℝ) (x : TypeTwoLieAlgebra a) (i : Fin 4) :
    (typeTwoBasis a).repr x i = x.coords i := by simp [typeTwoBasis]

instance instModuleFiniteTypeTwoLieAlgebra (a : ℝ) : Module.Finite ℝ (TypeTwoLieAlgebra a) :=
  Module.Finite.equiv TypeTwoLieAlgebra.equivFun.symm
instance instModuleFreeTypeTwoLieAlgebra (a : ℝ) : Module.Free ℝ (TypeTwoLieAlgebra a) :=
  Module.Free.of_basis (typeTwoBasis a)

@[simp] theorem finrank_typeTwoLieAlgebra (a : ℝ) :
    Module.finrank ℝ (TypeTwoLieAlgebra a) = 4 := by
  rw [Module.finrank_eq_card_basis (typeTwoBasis a), Fintype.card_fin]

/-- Complete bracket table on `typeTwoBasis a`: `[y_1, y_4] = a y_1`, `[y_2, y_4] = y_2`,
`[y_3, y_4] = y_2 + y_3`, antisymmetric partners, and `0` on all remaining basis pairs. -/
@[simp] theorem lie_typeTwoBasis (a : ℝ) (i j : Fin 4) :
    ⁅typeTwoBasis a i, typeTwoBasis a j⁆ =
      if i = 0 ∧ j = 3 then a • typeTwoBasis a 0
      else if i = 3 ∧ j = 0 then (-a) • typeTwoBasis a 0
      else if i = 1 ∧ j = 3 then typeTwoBasis a 1
      else if i = 3 ∧ j = 1 then -typeTwoBasis a 1
      else if i = 2 ∧ j = 3 then typeTwoBasis a 1 + typeTwoBasis a 2
      else if i = 3 ∧ j = 2 then -(typeTwoBasis a 1 + typeTwoBasis a 2)
      else 0 := by fin_cases i <;> fin_cases j <;> (ext k; fin_cases k <;> simp)

/-- The 4-dimensional real Lie algebra with the literal misprinted bracket
`[y_3, y_4] = y_1 + y_2` from line 1620 of `Poisson-like-va.tex` (alongside `[y_1, y_4] = a y_1`
and `[y_2, y_4] = y_2`). -/
@[ext]
structure TypeTwoMisprintedLieAlgebra (a : ℝ) where
  /-- Coordinates `(x_1, x_2, x_3, x_4)` in the standard basis `(y_1, y_2, y_3, y_4)`. -/
  coords : Fin 4 → ℝ

namespace TypeTwoMisprintedLieAlgebra

variable {a : ℝ}

instance instZero : Zero (TypeTwoMisprintedLieAlgebra a) := ⟨⟨0⟩⟩
instance instAdd : Add (TypeTwoMisprintedLieAlgebra a) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg (TypeTwoMisprintedLieAlgebra a) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance instSub : Sub (TypeTwoMisprintedLieAlgebra a) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance instSMulReal : SMul ℝ (TypeTwoMisprintedLieAlgebra a) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

@[simp, grind =] theorem zero_coords : (0 : TypeTwoMisprintedLieAlgebra a).coords = 0 := by rfl
@[simp, grind =] theorem add_coords (x y : TypeTwoMisprintedLieAlgebra a) :
    (x + y).coords = x.coords + y.coords := by rfl
@[simp, grind =] theorem neg_coords (x : TypeTwoMisprintedLieAlgebra a) :
    (-x).coords = -x.coords := by rfl
@[simp, grind =] theorem sub_coords (x y : TypeTwoMisprintedLieAlgebra a) :
    (x - y).coords = x.coords - y.coords := by rfl
@[simp, grind =] theorem smul_coords (r : ℝ) (x : TypeTwoMisprintedLieAlgebra a) :
    (r • x).coords = r • x.coords := by rfl

instance instAddCommGroup : AddCommGroup (TypeTwoMisprintedLieAlgebra a) where
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add x := by ext i; exact zero_add (x.coords i)
  add_zero x := by ext i; exact add_zero (x.coords i)
  nsmul n x := ⟨n • x.coords⟩; nsmul_zero x := by ext i; exact zero_nsmul (x.coords i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.coords i) n
  zsmul n x := ⟨n • x.coords⟩; zsmul_zero' x := by ext i; exact zero_zsmul (x.coords i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x.coords i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x.coords i)
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

instance instModule : Module ℝ (TypeTwoMisprintedLieAlgebra a) where
  one_smul x := by ext i; exact one_smul ℝ (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  zero_smul x := by ext i; exact zero_smul ℝ (x.coords i)
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)

instance instBracket :
    Bracket (TypeTwoMisprintedLieAlgebra a) (TypeTwoMisprintedLieAlgebra a) where
  bracket x z := ⟨![a * (x.coords 0 * z.coords 3 - x.coords 3 * z.coords 0) +
      (x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2),
    (x.coords 1 * z.coords 3 - x.coords 3 * z.coords 1) +
      (x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2), 0, 0]⟩

@[simp, grind =] theorem lie_coords (x z : TypeTwoMisprintedLieAlgebra a) :
    ⁅x, z⁆.coords = ![a * (x.coords 0 * z.coords 3 - x.coords 3 * z.coords 0) +
        (x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2),
      (x.coords 1 * z.coords 3 - x.coords 3 * z.coords 1) +
        (x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2), 0, 0] := by rfl

instance instLieRing : LieRing (TypeTwoMisprintedLieAlgebra a) where
  add_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_self _ := by ext i; fin_cases i <;> simp [-mul_eq_zero] <;> ring
  leibniz_lie _ _ _ := by ext i; fin_cases i <;> simp [-mul_eq_zero] <;> ring

instance instLieAlgebra : LieAlgebra ℝ (TypeTwoMisprintedLieAlgebra a) where
  lie_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- Coordinate `ℝ`-linear equivalence `TypeTwoMisprintedLieAlgebra a ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
def equivFun : TypeTwoMisprintedLieAlgebra a ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := coords; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem equivFun_apply (x : TypeTwoMisprintedLieAlgebra a) :
    equivFun x = x.coords := by rfl
@[simp, grind =] theorem equivFun_symm_apply (a : ℝ) (v : Fin 4 → ℝ) :
    (equivFun.symm v : TypeTwoMisprintedLieAlgebra a).coords = v := by rfl

end TypeTwoMisprintedLieAlgebra

/-- Standard basis of `TypeTwoMisprintedLieAlgebra a`, indexed by `Fin 4`. -/
noncomputable def typeTwoMisprintedBasis (a : ℝ) :
    Module.Basis (Fin 4) ℝ (TypeTwoMisprintedLieAlgebra a) :=
  (Pi.basisFun ℝ (Fin 4)).map TypeTwoMisprintedLieAlgebra.equivFun.symm

theorem typeTwoMisprintedBasis_def (a : ℝ) :
    typeTwoMisprintedBasis a =
      (Pi.basisFun ℝ (Fin 4)).map TypeTwoMisprintedLieAlgebra.equivFun.symm := by rfl
@[simp, grind =] theorem typeTwoMisprintedBasis_coords (a : ℝ) (i : Fin 4) :
    (typeTwoMisprintedBasis a i).coords = Pi.single i 1 := by simp [typeTwoMisprintedBasis]
@[simp, grind =] theorem typeTwoMisprintedBasis_repr_apply (a : ℝ)
    (x : TypeTwoMisprintedLieAlgebra a) (i : Fin 4) :
    (typeTwoMisprintedBasis a).repr x i = x.coords i := by simp [typeTwoMisprintedBasis]

@[simp] theorem lie_typeTwoMisprintedBasis (a : ℝ) (i j : Fin 4) :
    ⁅typeTwoMisprintedBasis a i, typeTwoMisprintedBasis a j⁆ =
      if i = 0 ∧ j = 3 then a • typeTwoMisprintedBasis a 0
      else if i = 3 ∧ j = 0 then (-a) • typeTwoMisprintedBasis a 0
      else if i = 1 ∧ j = 3 then typeTwoMisprintedBasis a 1
      else if i = 3 ∧ j = 1 then -typeTwoMisprintedBasis a 1
      else if i = 2 ∧ j = 3 then typeTwoMisprintedBasis a 0 + typeTwoMisprintedBasis a 1
      else if i = 3 ∧ j = 2 then -(typeTwoMisprintedBasis a 0 + typeTwoMisprintedBasis a 1)
      else 0 := by fin_cases i <;> fin_cases j <;> (ext k; fin_cases k <;> simp)

/-- **Erratum #2 counterexample**: on `TypeTwoMisprintedLieAlgebra a` (where `[y_3, y_4] =
y_1 + y_2` as printed on line 1620), `d(z_3) = 0 ≠ -z_{34}`, refuting the formula `d(z_3) =
-z_3 ∧ z_4` on line 1626 of `Poisson-like-va.tex`. -/
theorem typeTwo_bracket_typo_counterexample (a : ℝ) :
    let b := typeTwoMisprintedBasis a
    let z : Fin 4 → ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoMisprintedLieAlgebra a)) :=
      fun i ↦ ExteriorAlgebra.ι ℝ (b.dualBasis i)
    ChevalleyEilenberg.diff b (z 2) = 0 ∧ ChevalleyEilenberg.diff b (z 2) ≠ -(z 2 * z 3) := by
  dsimp only; set b := typeTwoMisprintedBasis a
  have hdz2 : ChevalleyEilenberg.diff b (ExteriorAlgebra.ι ℝ (b.dualBasis 2)) = 0 := by
    rw [ChevalleyEilenberg.diff_ι, ChevalleyEilenberg.oneDiff_def, Fin.sum_univ_four]
    simp [b, Finset.sum_filter, Fin.sum_univ_four]
  have hp := exteriorPairing_fin4_two b
    (by decide : (2 : Fin 4) < 3) (by decide : (2 : Fin 4) < 3)
  refine ⟨hdz2, fun h ↦ ?_⟩; rw [hdz2] at h
  have h0 := congrArg (fun ω ↦ ExteriorAlgebra.exteriorPairing ℝ (TypeTwoMisprintedLieAlgebra a) ω
    (ExteriorAlgebra.ι ℝ (b 2) * ExteriorAlgebra.ι ℝ (b 3))) h
  simp only [map_zero, map_neg, LinearMap.zero_apply, LinearMap.neg_apply] at h0
  rw [hp] at h0; norm_num at h0

end TypeTwoCarrier

/-! ### 2. Exterior generators and Chevalley–Eilenberg differential on `TypeTwoLieAlgebra*` -/

section TypeTwoGeneratorsAndDiff

/-- Degree-`1` multivector generator `y_{i+1} = ι(typeTwoBasis a i)` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY (a : ℝ) (i : Fin 4) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  ExteriorAlgebra.ι ℝ (typeTwoBasis a i)

theorem typeTwoY_def (a : ℝ) (i : Fin 4) :
    typeTwoY a i = ExteriorAlgebra.ι ℝ (typeTwoBasis a i) := by rfl

@[simp]
private lemma ι_typeTwoBasis (a : ℝ) (i : Fin 4) :
    ExteriorAlgebra.ι ℝ (typeTwoBasis a i) = typeTwoY a i := by rfl

private abbrev T2Alg (a : ℝ) := ExteriorAlgebra ℝ (TypeTwoLieAlgebra a)
private abbrev T2Dual (a : ℝ) := ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a))
private noncomputable abbrev t2Y := typeTwoY

/-- Ordered bivector basis element `y_{12} = y_1 ∧ y_2` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY12 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 0 * typeTwoY a 1
/-- Ordered bivector basis element `y_{13} = y_1 ∧ y_3` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY13 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 0 * typeTwoY a 2
/-- Ordered bivector basis element `y_{14} = y_1 ∧ y_4` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY14 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 0 * typeTwoY a 3
/-- Ordered bivector basis element `y_{23} = y_2 ∧ y_3` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY23 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 1 * typeTwoY a 2
/-- Ordered bivector basis element `y_{24} = y_2 ∧ y_4` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY24 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 1 * typeTwoY a 3
/-- Ordered bivector basis element `y_{34} = y_3 ∧ y_4` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY34 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 2 * typeTwoY a 3

theorem typeTwoY12_def (a : ℝ) : typeTwoY12 a = typeTwoY a 0 * typeTwoY a 1 := by rfl
theorem typeTwoY13_def (a : ℝ) : typeTwoY13 a = typeTwoY a 0 * typeTwoY a 2 := by rfl
theorem typeTwoY14_def (a : ℝ) : typeTwoY14 a = typeTwoY a 0 * typeTwoY a 3 := by rfl
theorem typeTwoY23_def (a : ℝ) : typeTwoY23 a = typeTwoY a 1 * typeTwoY a 2 := by rfl
theorem typeTwoY24_def (a : ℝ) : typeTwoY24 a = typeTwoY a 1 * typeTwoY a 3 := by rfl
theorem typeTwoY34_def (a : ℝ) : typeTwoY34 a = typeTwoY a 2 * typeTwoY a 3 := by rfl

/-- Ordered trivector basis element `y_{123} = y_1 ∧ y_2 ∧ y_3` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY123 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 0 * typeTwoY a 1 * typeTwoY a 2
/-- Ordered trivector basis element `y_{124} = y_1 ∧ y_2 ∧ y_4` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY124 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 0 * typeTwoY a 1 * typeTwoY a 3
/-- Ordered trivector basis element `y_{134} = y_1 ∧ y_3 ∧ y_4` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY134 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 0 * typeTwoY a 2 * typeTwoY a 3
/-- Ordered trivector basis element `y_{234} = y_2 ∧ y_3 ∧ y_4` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY234 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 1 * typeTwoY a 2 * typeTwoY a 3

theorem typeTwoY123_def (a : ℝ) :
    typeTwoY123 a = typeTwoY a 0 * typeTwoY a 1 * typeTwoY a 2 := by rfl
theorem typeTwoY124_def (a : ℝ) :
    typeTwoY124 a = typeTwoY a 0 * typeTwoY a 1 * typeTwoY a 3 := by rfl
theorem typeTwoY134_def (a : ℝ) :
    typeTwoY134 a = typeTwoY a 0 * typeTwoY a 2 * typeTwoY a 3 := by rfl
theorem typeTwoY234_def (a : ℝ) :
    typeTwoY234 a = typeTwoY a 1 * typeTwoY a 2 * typeTwoY a 3 := by rfl

/-- Top `4`-vector basis element `y_{1234} = y_1 ∧ y_2 ∧ y_3 ∧ y_4` on `TypeTwoLieAlgebra a`. -/
noncomputable def typeTwoY1234 (a : ℝ) : ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  typeTwoY a 0 * typeTwoY a 1 * typeTwoY a 2 * typeTwoY a 3

theorem typeTwoY1234_def (a : ℝ) :
    typeTwoY1234 a = typeTwoY a 0 * typeTwoY a 1 * typeTwoY a 2 * typeTwoY a 3 := by rfl

@[simp] private lemma t2y_self (a : ℝ) (i : Fin 4) : typeTwoY a i * typeTwoY a i = 0 :=
  ExteriorAlgebra.ι_sq_zero _
@[simp] private lemma t2y_mul_self (a : ℝ) (i : Fin 4) (x : T2Alg a) :
    typeTwoY a i * (typeTwoY a i * x) = 0 := by rw [← mul_assoc, t2y_self, zero_mul]
@[simp] private lemma mul_t2y_self (a : ℝ) (x : T2Alg a) (i : Fin 4) :
    x * typeTwoY a i * typeTwoY a i = 0 := by rw [mul_assoc, t2y_self, mul_zero]

private lemma t2y_swap (a : ℝ) (i j : Fin 4) :
    typeTwoY a i * typeTwoY a j = -(typeTwoY a j * typeTwoY a i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
private lemma mul_t2y_swap (a : ℝ) (x : T2Alg a) (i j : Fin 4) :
    x * typeTwoY a i * typeTwoY a j = -(x * typeTwoY a j * typeTwoY a i) := by
  rw [mul_assoc, t2y_swap, mul_neg, ← mul_assoc]

@[simp] private lemma t2ysw10 (a : ℝ) : t2Y a 1 * t2Y a 0 = -(t2Y a 0 * t2Y a 1) := t2y_swap a 1 0
@[simp] private lemma t2ysw20 (a : ℝ) : t2Y a 2 * t2Y a 0 = -(t2Y a 0 * t2Y a 2) := t2y_swap a 2 0
@[simp] private lemma t2ysw21 (a : ℝ) : t2Y a 2 * t2Y a 1 = -(t2Y a 1 * t2Y a 2) := t2y_swap a 2 1
@[simp] private lemma t2ysw30 (a : ℝ) : t2Y a 3 * t2Y a 0 = -(t2Y a 0 * t2Y a 3) := t2y_swap a 3 0
@[simp] private lemma t2ysw31 (a : ℝ) : t2Y a 3 * t2Y a 1 = -(t2Y a 1 * t2Y a 3) := t2y_swap a 3 1
@[simp] private lemma t2ysw32 (a : ℝ) : t2Y a 3 * t2Y a 2 = -(t2Y a 2 * t2Y a 3) := t2y_swap a 3 2
@[simp] private lemma t2ymsw10 (a : ℝ) (x : T2Alg a) :
    x * t2Y a 1 * t2Y a 0 = -(x * t2Y a 0 * t2Y a 1) := mul_t2y_swap a x 1 0
@[simp] private lemma t2ymsw20 (a : ℝ) (x : T2Alg a) :
    x * t2Y a 2 * t2Y a 0 = -(x * t2Y a 0 * t2Y a 2) := mul_t2y_swap a x 2 0
@[simp] private lemma t2ymsw21 (a : ℝ) (x : T2Alg a) :
    x * t2Y a 2 * t2Y a 1 = -(x * t2Y a 1 * t2Y a 2) := mul_t2y_swap a x 2 1
@[simp] private lemma t2ymsw30 (a : ℝ) (x : T2Alg a) :
    x * t2Y a 3 * t2Y a 0 = -(x * t2Y a 0 * t2Y a 3) := mul_t2y_swap a x 3 0
@[simp] private lemma t2ymsw31 (a : ℝ) (x : T2Alg a) :
    x * t2Y a 3 * t2Y a 1 = -(x * t2Y a 1 * t2Y a 3) := mul_t2y_swap a x 3 1
@[simp] private lemma t2ymsw32 (a : ℝ) (x : T2Alg a) :
    x * t2Y a 3 * t2Y a 2 = -(x * t2Y a 2 * t2Y a 3) := mul_t2y_swap a x 3 2

/-- Dual degree-`1` generator `z_{i+1} = ι((typeTwoBasis a).dualBasis i)`. -/
noncomputable def typeTwoZ (a : ℝ) (i : Fin 4) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  ExteriorAlgebra.ι ℝ ((typeTwoBasis a).dualBasis i)

theorem typeTwoZ_def (a : ℝ) (i : Fin 4) :
    typeTwoZ a i = ExteriorAlgebra.ι ℝ ((typeTwoBasis a).dualBasis i) := by rfl

/-- Ordered `2`-form basis element `z_1 ∧ z_2` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ12 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 0 * typeTwoZ a 1
/-- Ordered `2`-form basis element `z_1 ∧ z_3` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ13 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 0 * typeTwoZ a 2
/-- Ordered `2`-form basis element `z_1 ∧ z_4` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ14 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 0 * typeTwoZ a 3
/-- Ordered `2`-form basis element `z_2 ∧ z_3` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ23 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 1 * typeTwoZ a 2
/-- Ordered `2`-form basis element `z_2 ∧ z_4` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ24 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 1 * typeTwoZ a 3
/-- Ordered `2`-form basis element `z_3 ∧ z_4` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ34 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 2 * typeTwoZ a 3

theorem typeTwoZ12_def (a : ℝ) : typeTwoZ12 a = typeTwoZ a 0 * typeTwoZ a 1 := by rfl
theorem typeTwoZ13_def (a : ℝ) : typeTwoZ13 a = typeTwoZ a 0 * typeTwoZ a 2 := by rfl
theorem typeTwoZ14_def (a : ℝ) : typeTwoZ14 a = typeTwoZ a 0 * typeTwoZ a 3 := by rfl
theorem typeTwoZ23_def (a : ℝ) : typeTwoZ23 a = typeTwoZ a 1 * typeTwoZ a 2 := by rfl
theorem typeTwoZ24_def (a : ℝ) : typeTwoZ24 a = typeTwoZ a 1 * typeTwoZ a 3 := by rfl
theorem typeTwoZ34_def (a : ℝ) : typeTwoZ34 a = typeTwoZ a 2 * typeTwoZ a 3 := by rfl

/-- Ordered `3`-form basis element `z_1 ∧ z_2 ∧ z_3` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ123 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 0 * typeTwoZ a 1 * typeTwoZ a 2
/-- Ordered `3`-form basis element `z_1 ∧ z_2 ∧ z_4` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ124 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 0 * typeTwoZ a 1 * typeTwoZ a 3
/-- Ordered `3`-form basis element `z_1 ∧ z_3 ∧ z_4` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ134 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 0 * typeTwoZ a 2 * typeTwoZ a 3
/-- Ordered `3`-form basis element `z_2 ∧ z_3 ∧ z_4` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ234 (a : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 1 * typeTwoZ a 2 * typeTwoZ a 3
/-- Top `4`-form basis element `z_1 ∧ z_2 ∧ z_3 ∧ z_4` on `TypeTwoLieAlgebra a*`. -/
noncomputable def typeTwoZ1234 (a : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  typeTwoZ a 0 * typeTwoZ a 1 * typeTwoZ a 2 * typeTwoZ a 3

theorem typeTwoZ123_def (a : ℝ) :
    typeTwoZ123 a = typeTwoZ a 0 * typeTwoZ a 1 * typeTwoZ a 2 := by rfl
theorem typeTwoZ124_def (a : ℝ) :
    typeTwoZ124 a = typeTwoZ a 0 * typeTwoZ a 1 * typeTwoZ a 3 := by rfl
theorem typeTwoZ134_def (a : ℝ) :
    typeTwoZ134 a = typeTwoZ a 0 * typeTwoZ a 2 * typeTwoZ a 3 := by rfl
theorem typeTwoZ234_def (a : ℝ) :
    typeTwoZ234 a = typeTwoZ a 1 * typeTwoZ a 2 * typeTwoZ a 3 := by rfl
theorem typeTwoZ1234_def (a : ℝ) :
    typeTwoZ1234 a = typeTwoZ a 0 * typeTwoZ a 1 * typeTwoZ a 2 * typeTwoZ a 3 := by rfl

@[simp] private lemma t2z_self (a : ℝ) (i : Fin 4) : typeTwoZ a i * typeTwoZ a i = 0 :=
  ExteriorAlgebra.ι_sq_zero _
@[simp] private lemma t2z_mul_self (a : ℝ) (i : Fin 4) (x : T2Dual a) :
    typeTwoZ a i * (typeTwoZ a i * x) = 0 := by rw [← mul_assoc, t2z_self, zero_mul]
@[simp] private lemma mul_t2z_self (a : ℝ) (x : T2Dual a) (i : Fin 4) :
    x * typeTwoZ a i * typeTwoZ a i = 0 := by rw [mul_assoc, t2z_self, mul_zero]

private lemma mul_t2z_swap (a : ℝ) (x : T2Dual a) (i j : Fin 4) :
    x * typeTwoZ a i * typeTwoZ a j = -(x * typeTwoZ a j * typeTwoZ a i) := by
  rw [mul_assoc, typeTwoZ_def, typeTwoZ_def,
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
    ← typeTwoZ_def, ← typeTwoZ_def, mul_neg, ← mul_assoc]

@[simp] private lemma t2zmsw31 (a : ℝ) (x : T2Dual a) :
    x * typeTwoZ a 3 * typeTwoZ a 1 = -(x * typeTwoZ a 1 * typeTwoZ a 3) := mul_t2z_swap a x 3 1
@[simp] private lemma t2zmsw32 (a : ℝ) (x : T2Dual a) :
    x * typeTwoZ a 3 * typeTwoZ a 2 = -(x * typeTwoZ a 2 * typeTwoZ a 3) := mul_t2z_swap a x 3 2

private lemma typeTwoZ_mem_one (a : ℝ) (i : Fin 4) :
    typeTwoZ a i ∈ ⋀[ℝ]^1 (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
private lemma typeTwoZ_pair_mem_two (a : ℝ) (i j : Fin 4) :
    typeTwoZ a i * typeTwoZ a j ∈ ⋀[ℝ]^2 (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  SetLike.mul_mem_graded (typeTwoZ_mem_one a i) (typeTwoZ_mem_one a j)
private lemma typeTwoZ_triple_mem_three (a : ℝ) (i j k : Fin 4) :
    typeTwoZ a i * typeTwoZ a j * typeTwoZ a k ∈ ⋀[ℝ]^3 (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  SetLike.mul_mem_graded (typeTwoZ_pair_mem_two a i j) (typeTwoZ_mem_one a k)
private lemma typeTwoZ1234_mem_four (a : ℝ) :
    typeTwoZ1234 a ∈ ⋀[ℝ]^4 (Module.Dual ℝ (TypeTwoLieAlgebra a)) :=
  SetLike.mul_mem_graded (typeTwoZ_triple_mem_three a 0 1 2) (typeTwoZ_mem_one a 3)

private lemma t2_ep2 (a : ℝ) {i₁ i₂ j₁ j₂ : Fin 4}
    (hi : i₁ = 0 ∧ i₂ = 1 ∨ i₁ = 0 ∧ i₂ = 2 ∨ i₁ = 0 ∧ i₂ = 3 ∨
          i₁ = 1 ∧ i₂ = 2 ∨ i₁ = 1 ∧ i₂ = 3 ∨ i₁ = 2 ∧ i₂ = 3)
    (hj : j₁ = 0 ∧ j₂ = 1 ∨ j₁ = 0 ∧ j₂ = 2 ∨ j₁ = 0 ∧ j₂ = 3 ∨
          j₁ = 1 ∧ j₂ = 2 ∨ j₁ = 1 ∧ j₂ = 3 ∨ j₁ = 2 ∧ j₂ = 3) :
    ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a)
      (typeTwoZ a i₁ * typeTwoZ a i₂) (typeTwoY a j₁ * typeTwoY a j₂) =
    if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0 :=
  exteriorPairing_fin4_two (typeTwoBasis a)
    (by fin_cases i₁ <;> fin_cases i₂ <;> simp_all)
    (by fin_cases j₁ <;> fin_cases j₂ <;> simp_all)

private lemma t2_ep3 (a : ℝ) {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 4}
    (hi : i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 2 ∨ i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 3 ∨
          i₁ = 0 ∧ i₂ = 2 ∧ i₃ = 3 ∨ i₁ = 1 ∧ i₂ = 2 ∧ i₃ = 3)
    (hj : j₁ = 0 ∧ j₂ = 1 ∧ j₃ = 2 ∨ j₁ = 0 ∧ j₂ = 1 ∧ j₃ = 3 ∨
          j₁ = 0 ∧ j₂ = 2 ∧ j₃ = 3 ∨ j₁ = 1 ∧ j₂ = 2 ∧ j₃ = 3) :
    ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a)
      (typeTwoZ a i₁ * typeTwoZ a i₂ * typeTwoZ a i₃)
      (typeTwoY a j₁ * typeTwoY a j₂ * typeTwoY a j₃) =
    if i₁ = j₁ ∧ i₂ = j₂ ∧ i₃ = j₃ then 1 else 0 := by
  have hi' : i₁ < i₂ ∧ i₂ < i₃ := by fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> simp_all
  have hj' : j₁ < j₂ ∧ j₂ < j₃ := by fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> simp_all
  exact exteriorPairing_fin4_three (typeTwoBasis a) hi'.1 hi'.2 hj'.1 hj'.2

private lemma dualCoboundaryOp_t2_pair (a : ℝ) {π : T2Alg a}
    (hπ : π ∈ ⋀[ℝ]^2 (TypeTwoLieAlgebra a)) (i j : Fin 4) :
    dualCoboundaryOp (typeTwoBasis a) π (typeTwoZ a i * typeTwoZ a j) =
      ∑ r : Fin 4, ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a)
        (typeTwoZ a i * typeTwoZ a j)
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)) π
          (typeTwoY a r)) • typeTwoZ a r :=
  dualCoboundaryOp_fin4_of_mem_two (typeTwoBasis a) hπ (typeTwoZ_pair_mem_two a i j)

private lemma dualCoboundaryOp_t2_triple (a : ℝ) {π : T2Alg a}
    (hπ : π ∈ ⋀[ℝ]^2 (TypeTwoLieAlgebra a)) (i j k : Fin 4) :
    let dπ := coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)) π
    let ep := ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a)
    let Ω := typeTwoZ a i * typeTwoZ a j * typeTwoZ a k
    dualCoboundaryOp (typeTwoBasis a) π Ω =
      ep Ω (dπ (typeTwoY12 a)) • typeTwoZ12 a + ep Ω (dπ (typeTwoY13 a)) • typeTwoZ13 a +
      ep Ω (dπ (typeTwoY14 a)) • typeTwoZ14 a + ep Ω (dπ (typeTwoY23 a)) • typeTwoZ23 a +
      ep Ω (dπ (typeTwoY24 a)) • typeTwoZ24 a + ep Ω (dπ (typeTwoY34 a)) • typeTwoZ34 a :=
  dualCoboundaryOp_fin4_of_mem_three (typeTwoBasis a) hπ (typeTwoZ_triple_mem_three a i j k)

private lemma dualCoboundaryOp_t2_four (a : ℝ) {π : T2Alg a}
    (hπ : π ∈ ⋀[ℝ]^2 (TypeTwoLieAlgebra a)) :
    let dπ := coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)) π
    let ep := ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a)
    dualCoboundaryOp (typeTwoBasis a) π (typeTwoZ1234 a) =
      ep (typeTwoZ1234 a) (dπ (typeTwoY123 a)) • typeTwoZ123 a +
      ep (typeTwoZ1234 a) (dπ (typeTwoY124 a)) • typeTwoZ124 a +
      ep (typeTwoZ1234 a) (dπ (typeTwoY134 a)) • typeTwoZ134 a +
      ep (typeTwoZ1234 a) (dπ (typeTwoY234 a)) • typeTwoZ234 a :=
  dualCoboundaryOp_fin4_of_mem_four (typeTwoBasis a) hπ (typeTwoZ1234_mem_four a)

private lemma t2_dual_linearMap_eq_zero (a : ℝ) (T : T2Dual a →ₗ[ℝ] T2Dual a)
    (h0 : T 1 = 0) (h1 : ∀ i : Fin 4, T (typeTwoZ a i) = 0)
    (h2 : ∀ {i j : Fin 4}, i < j → T (typeTwoZ a i * typeTwoZ a j) = 0)
    (h3 : ∀ {i j k : Fin 4}, i < j → j < k → T (typeTwoZ a i * typeTwoZ a j * typeTwoZ a k) = 0)
    (h4 : T (typeTwoZ1234 a) = 0) : T = 0 :=
  fin4_dual_linearMap_eq_zero (typeTwoBasis a) T h0 h1 h2 h3 h4

private lemma fin4_lt2_cases {i j : Fin 4} (h : i < j) :
    i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨
    i = 1 ∧ j = 2 ∨ i = 1 ∧ j = 3 ∨ i = 2 ∧ j = 3 := by fin_cases i <;> fin_cases j <;> simp_all

private lemma fin4_lt3_cases {i j k : Fin 4} (h1 : i < j) (h2 : j < k) :
    i = 0 ∧ j = 1 ∧ k = 2 ∨ i = 0 ∧ j = 1 ∧ k = 3 ∨
    i = 0 ∧ j = 2 ∧ k = 3 ∨ i = 1 ∧ j = 2 ∧ k = 3 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma diff_ι_typeTwo (a : ℝ) (α : Module.Dual ℝ (TypeTwoLieAlgebra a)) :
    ChevalleyEilenberg.diff (typeTwoBasis a) (ExteriorAlgebra.ι ℝ α) =
      (-α ⁅typeTwoBasis a 0, typeTwoBasis a 1⁆) • typeTwoZ12 a +
      (-α ⁅typeTwoBasis a 0, typeTwoBasis a 2⁆) • typeTwoZ13 a +
      (-α ⁅typeTwoBasis a 0, typeTwoBasis a 3⁆) • typeTwoZ14 a +
      (-α ⁅typeTwoBasis a 1, typeTwoBasis a 2⁆) • typeTwoZ23 a +
      (-α ⁅typeTwoBasis a 1, typeTwoBasis a 3⁆) • typeTwoZ24 a +
      (-α ⁅typeTwoBasis a 2, typeTwoBasis a 3⁆) • typeTwoZ34 a := by
  rw [ChevalleyEilenberg.diff_ι, ChevalleyEilenberg.oneDiff_def, Fin.sum_univ_four]
  simp only [show Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} by decide,
    show Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3} by decide,
    show Finset.univ.filter ((2 : Fin 4) < ·) = {3} by decide,
    show Finset.univ.filter ((3 : Fin 4) < ·) = ∅ by decide,
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_singleton, Finset.sum_empty,
    ← typeTwoZ_def, ← typeTwoZ12_def, ← typeTwoZ13_def, ← typeTwoZ14_def,
    ← typeTwoZ23_def, ← typeTwoZ24_def, ← typeTwoZ34_def, add_zero]
  abel

/-- Chevalley–Eilenberg differential on `[z_1, z_2, z_3, z_4]` of `TypeTwoLieAlgebra a*`
(lines 1624–1626). -/
theorem diff_typeTwoZ (a : ℝ) :
    (fun i : Fin 4 ↦ ChevalleyEilenberg.diff (typeTwoBasis a) (typeTwoZ a i)) =
      ![-a • typeTwoZ14 a, -typeTwoZ24 a - typeTwoZ34 a, -typeTwoZ34 a, 0] := by
  ext i; fin_cases i <;> · dsimp; rw [typeTwoZ_def, diff_ι_typeTwo]; simp [sub_eq_add_neg]

@[simp] private lemma diff_t2z0 (a : ℝ) :
    ChevalleyEilenberg.diff (typeTwoBasis a) (typeTwoZ a 0) = -a • typeTwoZ14 a :=
  congrFun (diff_typeTwoZ a) 0
@[simp] private lemma diff_t2z1 (a : ℝ) :
    ChevalleyEilenberg.diff (typeTwoBasis a) (typeTwoZ a 1) = -typeTwoZ24 a - typeTwoZ34 a :=
  congrFun (diff_typeTwoZ a) 1
@[simp] private lemma diff_t2z2 (a : ℝ) :
    ChevalleyEilenberg.diff (typeTwoBasis a) (typeTwoZ a 2) = -typeTwoZ34 a :=
  congrFun (diff_typeTwoZ a) 2
@[simp] private lemma diff_t2z3 (a : ℝ) :
    ChevalleyEilenberg.diff (typeTwoBasis a) (typeTwoZ a 3) = 0 := congrFun (diff_typeTwoZ a) 3

private lemma diff_t2z_mul (a : ℝ) (i : Fin 4) (ω : T2Dual a) :
    ChevalleyEilenberg.diff (typeTwoBasis a) (typeTwoZ a i * ω) =
      ChevalleyEilenberg.diff (typeTwoBasis a) (typeTwoZ a i) * ω -
        typeTwoZ a i * ChevalleyEilenberg.diff (typeTwoBasis a) ω := by
  rw [typeTwoZ_def, ChevalleyEilenberg.diff_mul_of_mem_exteriorPower (typeTwoBasis a)
    (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _) ω, pow_one, neg_one_smul, sub_eq_add_neg]

private lemma fin4_vec_eq {α β : Type*} {f : α → β} {x₀ x₁ x₂ x₃ : α} {y₀ y₁ y₂ y₃ : β}
    (h : (fun m : Fin 4 ↦ f (![x₀, x₁, x₂, x₃] m)) = ![y₀, y₁, y₂, y₃]) :
    f x₀ = y₀ ∧ f x₁ = y₁ ∧ f x₂ = y₂ ∧ f x₃ = y₃ :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

private lemma fin6_vec_eq {α β : Type*} {f : α → β} {x₀ x₁ x₂ x₃ x₄ x₅ : α}
    {y₀ y₁ y₂ y₃ y₄ y₅ : β}
    (h : (fun m : Fin 6 ↦ f (![x₀, x₁, x₂, x₃, x₄, x₅] m)) = ![y₀, y₁, y₂, y₃, y₄, y₅]) :
    f x₀ = y₀ ∧ f x₁ = y₁ ∧ f x₂ = y₂ ∧ f x₃ = y₃ ∧ f x₄ = y₄ ∧ f x₅ = y₅ :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4, congrFun h 5⟩

/-- Chevalley–Eilenberg differential on `[z_{12}, z_{13}, z_{14}, z_{23}, z_{24}, z_{34}]` of
`TypeTwoLieAlgebra a*` (lines 1628–1630). -/
theorem diff_typeTwo_basis2 (a : ℝ) :
    (fun m : Fin 6 ↦ ChevalleyEilenberg.diff (typeTwoBasis a)
        (![typeTwoZ12 a, typeTwoZ13 a, typeTwoZ14 a,
           typeTwoZ23 a, typeTwoZ24 a, typeTwoZ34 a] m)) =
      ![(a + 1) • typeTwoZ124 a + typeTwoZ134 a, (a + 1) • typeTwoZ134 a, 0,
        (2 : ℝ) • typeTwoZ234 a, 0, 0] := by
  ext m; fin_cases m
  · dsimp; rw [typeTwoZ12_def, diff_t2z_mul, diff_t2z0, diff_t2z1]
    simp [typeTwoZ14_def, typeTwoZ24_def, typeTwoZ34_def, typeTwoZ124_def, typeTwoZ134_def,
      mul_sub, neg_mul, mul_neg, ← mul_assoc]; module
  · dsimp; rw [typeTwoZ13_def, diff_t2z_mul, diff_t2z0, diff_t2z2]
    simp [typeTwoZ14_def, typeTwoZ34_def, typeTwoZ134_def, neg_mul, mul_neg, ← mul_assoc]; module
  · dsimp; rw [typeTwoZ14_def, diff_t2z_mul, diff_t2z0, diff_t2z3]; simp [typeTwoZ14_def, neg_mul]
  · dsimp; rw [typeTwoZ23_def, diff_t2z_mul, diff_t2z1, diff_t2z2]
    simp [typeTwoZ24_def, typeTwoZ34_def, typeTwoZ234_def, sub_mul, neg_mul, mul_neg, ← mul_assoc]
    module
  · dsimp; rw [typeTwoZ24_def, diff_t2z_mul, diff_t2z1, diff_t2z3]
    simp [typeTwoZ24_def, typeTwoZ34_def, sub_mul, neg_mul]
  · dsimp; rw [typeTwoZ34_def, diff_t2z_mul, diff_t2z2, diff_t2z3]; simp [typeTwoZ34_def, neg_mul]

/-- Chevalley–Eilenberg differential on `[z_{123}, z_{124}, z_{134}, z_{234}]` of
`TypeTwoLieAlgebra a*` (lines 1632–1634). -/
theorem diff_typeTwo_basis3 (a : ℝ) :
    (fun m : Fin 4 ↦ ChevalleyEilenberg.diff (typeTwoBasis a)
        (![typeTwoZ123 a, typeTwoZ124 a, typeTwoZ134 a, typeTwoZ234 a] m)) =
      ![(-a - 2) • typeTwoZ1234 a, 0, 0, 0] := by
  obtain ⟨_, _, _, h3, h4, h5⟩ := fin6_vec_eq (diff_typeTwo_basis2 a)
  ext m; fin_cases m
  · dsimp; rw [typeTwoZ123_def, mul_assoc, diff_t2z_mul, diff_t2z0, ← typeTwoZ23_def, h3]
    simp [typeTwoZ14_def, typeTwoZ23_def, typeTwoZ234_def, typeTwoZ1234_def,
      neg_mul, ← mul_assoc]; module
  · dsimp; rw [typeTwoZ124_def, mul_assoc, diff_t2z_mul, diff_t2z0, ← typeTwoZ24_def, h4]
    simp [typeTwoZ14_def, typeTwoZ24_def, neg_mul, ← mul_assoc]
  · dsimp; rw [typeTwoZ134_def, mul_assoc, diff_t2z_mul, diff_t2z0, ← typeTwoZ34_def, h5]
    simp [typeTwoZ14_def, typeTwoZ34_def, neg_mul, ← mul_assoc]
  · dsimp; rw [typeTwoZ234_def, mul_assoc, diff_t2z_mul, diff_t2z1, ← typeTwoZ34_def, h5]
    simp [typeTwoZ24_def, typeTwoZ34_def, sub_mul, neg_mul, ← mul_assoc]

/-- Chevalley–Eilenberg differential on `z_{1234}` of `TypeTwoLieAlgebra a*` (lines 1636–1638). -/
theorem diff_typeTwo_z1234 (a : ℝ) :
    ChevalleyEilenberg.diff (typeTwoBasis a) (typeTwoZ1234 a) = 0 := by
  obtain ⟨_, _, _, h3⟩ := fin4_vec_eq (diff_typeTwo_basis3 a)
  rw [typeTwoZ1234_def, mul_assoc (typeTwoZ a 0), mul_assoc (typeTwoZ a 0), diff_t2z_mul,
    diff_t2z0, ← typeTwoZ234_def, h3]
  simp [typeTwoZ14_def, typeTwoZ234_def, neg_mul, ← mul_assoc]

end TypeTwoGeneratorsAndDiff

/-! ### 3. Schouten half-bracket, Erratum #3, and 5-case Poisson classification -/

section TypeTwoSchoutenClassification

/-- General bivector `π = C_1 y_{12} + C_2 y_{13} + C_3 y_{14} + C_4 y_{23} + C_5 y_{24} +
C_6 y_{34}` on `TypeTwoLieAlgebra a` (lines 1644–1647). -/
noncomputable def typeTwoBivector (a : ℝ) (C : Fin 6 → ℝ) :
    ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  C 0 • typeTwoY12 a + C 1 • typeTwoY13 a + C 2 • typeTwoY14 a +
    C 3 • typeTwoY23 a + C 4 • typeTwoY24 a + C 5 • typeTwoY34 a

theorem typeTwoBivector_def (a : ℝ) (C : Fin 6 → ℝ) :
    typeTwoBivector a C =
      C 0 • typeTwoY12 a + C 1 • typeTwoY13 a + C 2 • typeTwoY14 a +
        C 3 • typeTwoY23 a + C 4 • typeTwoY24 a + C 5 • typeTwoY34 a := by rfl

private lemma typeTwoY_mem_one (a : ℝ) (i : Fin 4) :
    typeTwoY a i ∈ ⋀[ℝ]^1 (TypeTwoLieAlgebra a) :=
  TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _

private lemma typeTwoY_pair_mem_two (a : ℝ) (i j : Fin 4) :
    typeTwoY a i * typeTwoY a j ∈ ⋀[ℝ]^2 (TypeTwoLieAlgebra a) :=
  SetLike.mul_mem_graded (typeTwoY_mem_one a i) (typeTwoY_mem_one a j)

theorem typeTwoBivector_mem_exteriorPower (a : ℝ) (C : Fin 6 → ℝ) :
    typeTwoBivector a C ∈ ⋀[ℝ]^2 (TypeTwoLieAlgebra a) := by
  rw [typeTwoBivector_def]; repeat' apply add_mem
  all_goals exact Submodule.smul_mem _ _ (typeTwoY_pair_mem_two a _ _)

private lemma t2_ιMulti_one (a : ℝ) (v : Fin 1 → TypeTwoLieAlgebra a) :
    ExteriorAlgebra.ιMulti ℝ 1 v = ExteriorAlgebra.ι ℝ (v 0) := by
  simp [ExteriorAlgebra.ιMulti_succ_apply]
private lemma t2_ιMulti_two (a : ℝ) (v : Fin 2 → TypeTwoLieAlgebra a) :
    ExteriorAlgebra.ιMulti ℝ 2 v = ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, t2_ιMulti_one]; rfl
private lemma t2_ιMulti_two_y (a : ℝ) (p q : Fin 4) :
    ExteriorAlgebra.ιMulti ℝ 2 ![typeTwoBasis a p, typeTwoBasis a q] =
      typeTwoY a p * typeTwoY a q := by rw [t2_ιMulti_two]; rfl
private lemma t2_ιMulti_three_y (a : ℝ) (r s t : Fin 4) :
    ExteriorAlgebra.ιMulti ℝ 3 ![typeTwoBasis a r, typeTwoBasis a s, typeTwoBasis a t] =
      typeTwoY a r * typeTwoY a s * typeTwoY a t := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, t2_ιMulti_two, mul_assoc]; rfl

private lemma schouten_typeTwoY_two_one (a : ℝ) (p q r : Fin 4) :
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
        (typeTwoY a p * typeTwoY a q) (typeTwoY a r) =
      ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a p, typeTwoBasis a r⁆ * typeTwoY a q -
        ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a q, typeTwoBasis a r⁆ * typeTwoY a p := by
  rw [← t2_ιMulti_two_y, typeTwoY_def a r, ExteriorAlgebra.schoutenBracket_ιMulti_ι,
    Fin.sum_univ_two]
  simp [sub_eq_add_neg]

private lemma schouten_typeTwoY_two_two (a : ℝ) (p q r s : Fin 4) :
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
        (typeTwoY a p * typeTwoY a q) (typeTwoY a r * typeTwoY a s) =
      ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a p, typeTwoBasis a r⁆ * typeTwoY a q * typeTwoY a s -
        ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a q, typeTwoBasis a r⁆ * typeTwoY a p * typeTwoY a s -
        ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a p, typeTwoBasis a s⁆ * typeTwoY a q * typeTwoY a r +
        ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a q, typeTwoBasis a s⁆ *
          typeTwoY a p * typeTwoY a r := by
  rw [← t2_ιMulti_two_y a p q, ← t2_ιMulti_two_y a r s,
    ExteriorAlgebra.schoutenBracket_ιMulti_mul_ιMulti,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, t2_ιMulti_one, Function.comp_apply,
    show (0 : Fin 2).succAbove 0 = 1 from rfl, show (1 : Fin 2).succAbove 0 = 0 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, ι_typeTwoBasis]
  norm_num; abel

private lemma schouten_typeTwoY_two_three (a : ℝ) (p q r s t : Fin 4) :
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
        (typeTwoY a p * typeTwoY a q) (typeTwoY a r * typeTwoY a s * typeTwoY a t) =
      ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a p, typeTwoBasis a r⁆ * typeTwoY a q *
          (typeTwoY a s * typeTwoY a t) -
        ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a q, typeTwoBasis a r⁆ * typeTwoY a p *
          (typeTwoY a s * typeTwoY a t) -
        ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a p, typeTwoBasis a s⁆ * typeTwoY a q *
          (typeTwoY a r * typeTwoY a t) +
        ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a q, typeTwoBasis a s⁆ * typeTwoY a p *
          (typeTwoY a r * typeTwoY a t) +
        ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a p, typeTwoBasis a t⁆ * typeTwoY a q *
          (typeTwoY a r * typeTwoY a s) -
        ExteriorAlgebra.ι ℝ ⁅typeTwoBasis a q, typeTwoBasis a t⁆ * typeTwoY a p *
          (typeTwoY a r * typeTwoY a s) := by
  rw [← t2_ιMulti_two_y a p q, ← t2_ιMulti_three_y a r s t,
    ExteriorAlgebra.schoutenBracket_ιMulti_mul_ιMulti,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, t2_ιMulti_one, t2_ιMulti_two,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ι_typeTwoBasis,
    show ![typeTwoBasis a r, typeTwoBasis a s, typeTwoBasis a t] 2 = typeTwoBasis a t from rfl,
    show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl,
    show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
    show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl]
  norm_num; abel

private lemma sb_t2_general (a : ℝ) (C : Fin 6 → ℝ) (X : T2Alg a) :
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a) (typeTwoBivector a C) X =
      C 0 • ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
          (typeTwoY a 0 * typeTwoY a 1) X +
      C 1 • ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
          (typeTwoY a 0 * typeTwoY a 2) X +
      C 2 • ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
          (typeTwoY a 0 * typeTwoY a 3) X +
      C 3 • ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
          (typeTwoY a 1 * typeTwoY a 2) X +
      C 4 • ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
          (typeTwoY a 1 * typeTwoY a 3) X +
      C 5 • ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
          (typeTwoY a 2 * typeTwoY a 3) X := by
  simp only [typeTwoBivector_def, typeTwoY12_def, typeTwoY13_def, typeTwoY14_def,
    typeTwoY23_def, typeTwoY24_def, typeTwoY34_def, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply]

/-- Exact Schouten half-bracket formula `(1 / 2) • [π, π]_S` for `π = typeTwoBivector a C`
(lines 1654–1661). -/
theorem half_schoutenBracket_typeTwoBivector (a : ℝ) (C : Fin 6 → ℝ) :
    (1 / 2 : ℝ) •
        ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
          (typeTwoBivector a C) (typeTwoBivector a C) =
      (-a * C 0 * C 5 + a * C 1 * C 4 - C 0 * C 5 + C 1 * C 4 - C 1 * C 5 - 2 * C 2 * C 3) •
          typeTwoY123 a +
        (a * C 2 * C 4 - C 2 * C 4 - C 2 * C 5) • typeTwoY124 a +
        (a * C 2 * C 5 - C 2 * C 5) • typeTwoY134 a +
        C 5 ^ 2 • typeTwoY234 a := by
  let sb := ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a) (typeTwoBivector a C)
  have h0 : sb (typeTwoY12 a) = (-a * C 5 - C 5) • typeTwoY123 a := by
    rw [typeTwoY12_def, sb_t2_general]; simp [schouten_typeTwoY_two_two, ← typeTwoY123_def]; module
  have h1 : sb (typeTwoY13 a) = (a * C 4 + C 4 - C 5) • typeTwoY123 a := by
    rw [typeTwoY13_def, sb_t2_general]
    simp [schouten_typeTwoY_two_two, add_mul, neg_mul, ← typeTwoY123_def]; module
  have h2 : sb (typeTwoY14 a) = (-2 * C 3) • typeTwoY123 a +
      (a * C 4 - C 4 - C 5) • typeTwoY124 a + (a * C 5 - C 5) • typeTwoY134 a := by
    rw [typeTwoY14_def, sb_t2_general]
    simp [schouten_typeTwoY_two_two, add_mul, neg_mul,
      ← typeTwoY123_def, ← typeTwoY124_def, ← typeTwoY134_def]; module
  have h3 : sb (typeTwoY23 a) = (-2 * C 2) • typeTwoY123 a := by
    rw [typeTwoY23_def, sb_t2_general]
    simp [schouten_typeTwoY_two_two, add_mul, neg_mul, ← typeTwoY123_def]; module
  have h4 : sb (typeTwoY24 a) =
      (a * C 1 + C 1) • typeTwoY123 a + (a * C 2 - C 2) • typeTwoY124 a := by
    rw [typeTwoY24_def, sb_t2_general]
    simp [schouten_typeTwoY_two_two, add_mul, neg_mul, ← typeTwoY123_def, ← typeTwoY124_def]; module
  have h5 : sb (typeTwoY34 a) = (-a * C 0 - C 0 - C 1) • typeTwoY123 a +
      (-C 2) • typeTwoY124 a + (a * C 2 - C 2) • typeTwoY134 a + (2 * C 5) • typeTwoY234 a := by
    rw [typeTwoY34_def, sb_t2_general]
    simp [schouten_typeTwoY_two_two, add_mul, neg_mul,
      ← typeTwoY123_def, ← typeTwoY124_def, ← typeTwoY134_def, ← typeTwoY234_def]; module
  change (1 / 2 : ℝ) • sb (typeTwoBivector a C) = _
  rw [typeTwoBivector_def]; simp only [map_add, map_smul, h0, h1, h2, h3, h4, h5]; module

/-- **Erratum #3 counterexample**: at `C = ![0, 0, 0, 0, 0, 1]`, `π = y_{34}` satisfies
`[π, π]_S = 2 y_{234} ≠ 1 y_{234}`, refuting the missing factor of `2` on the right-hand side of
`[π, π]_S` on lines 1654–1661 of `Poisson-like-va.tex`. -/
theorem typeTwo_schouten_factor_two_counterexample (a : ℝ) :
    let C : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 1]
    typeTwoBivector a C = typeTwoY34 a ∧
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
        (typeTwoBivector a C) (typeTwoBivector a C) = (2 : ℝ) • typeTwoY234 a ∧
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
        (typeTwoBivector a C) (typeTwoBivector a C) ≠ (1 : ℝ) • typeTwoY234 a := by
  dsimp only
  have hsb : ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
      (typeTwoBivector a ![0, 0, 0, 0, 0, 1]) (typeTwoBivector a ![0, 0, 0, 0, 0, 1]) =
      (2 : ℝ) • typeTwoY234 a := by
    simpa [smul_smul] using congrArg ((2 : ℝ) • ·)
      (half_schoutenBracket_typeTwoBivector a ![0, 0, 0, 0, 0, 1])
  refine ⟨by simp [typeTwoBivector_def], hsb, fun h ↦ ?_⟩; rw [hsb] at h
  have h0 : (2 : ℝ) = 1 := by
    simpa [typeTwoZ234_def, typeTwoY234_def, t2_ep3] using
      congrArg (ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a) (typeTwoZ234 a)) h
  norm_num at h0

private lemma t2_trivector_linComb_eq_zero_iff (a c₀ c₁ c₂ c₃ : ℝ) :
    c₀ • typeTwoY123 a + c₁ • typeTwoY124 a + c₂ • typeTwoY134 a + c₃ • typeTwoY234 a = 0 ↔
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3⟩ ↦ by simp [h0, h1, h2, h3]⟩
  have hp := fun ω ↦ congrArg (ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a) ω) h
  rw [typeTwoY123_def, typeTwoY124_def, typeTwoY134_def, typeTwoY234_def] at hp
  exact ⟨by simpa [typeTwoZ123_def, t2_ep3] using hp (typeTwoZ123 a),
    by simpa [typeTwoZ124_def, t2_ep3] using hp (typeTwoZ124 a),
    by simpa [typeTwoZ134_def, t2_ep3] using hp (typeTwoZ134 a),
    by simpa [typeTwoZ234_def, t2_ep3] using hp (typeTwoZ234 a)⟩

/-- System of four polynomial equations characterizing `[π, π]_S = 0` on `TypeTwoLieAlgebra a`
(lines 1665–1669). -/
theorem schoutenBracket_typeTwoBivector_eq_zero_iff_eqns (a : ℝ) (C : Fin 6 → ℝ) :
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
        (typeTwoBivector a C) (typeTwoBivector a C) = 0 ↔
      (-a * C 0 * C 5 + a * C 1 * C 4 - C 0 * C 5 + C 1 * C 4 - C 1 * C 5 - 2 * C 2 * C 3 = 0 ∧
        a * C 2 * C 4 - C 2 * C 4 - C 2 * C 5 = 0 ∧
        a * C 2 * C 5 - C 2 * C 5 = 0 ∧ C 5 ^ 2 = 0) := by
  have hhalf : ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
        (typeTwoBivector a C) (typeTwoBivector a C) = 0 ↔
      (1 / 2 : ℝ) • ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
        (typeTwoBivector a C) (typeTwoBivector a C) = 0 :=
    ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ by simpa [smul_smul] using congrArg ((2 : ℝ) • ·) h⟩
  rw [hhalf, half_schoutenBracket_typeTwoBivector, t2_trivector_linComb_eq_zero_iff]

/-- Five-branch classification of Poisson bivectors `[π, π]_S = 0` on `TypeTwoLieAlgebra a`
(lines 1672–1686). -/
theorem schoutenBracket_typeTwoBivector_eq_zero_iff (a : ℝ) (C : Fin 6 → ℝ) :
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
        (typeTwoBivector a C) (typeTwoBivector a C) = 0 ↔
      (a = -1 ∧ C 2 = 0 ∧ C 5 = 0) ∨
      (a = 1 ∧ C 2 ≠ 0 ∧ C 3 = C 1 * C 4 / C 2 ∧ C 5 = 0) ∨
      (C 1 = 0 ∧ C 2 = 0 ∧ C 5 = 0) ∨
      (C 2 = 0 ∧ C 4 = 0 ∧ C 5 = 0) ∨
      (C 3 = 0 ∧ C 4 = 0 ∧ C 5 = 0) := by
  rw [schoutenBracket_typeTwoBivector_eq_zero_iff_eqns]
  refine ⟨fun ⟨heq1, heq2, _, heq4⟩ ↦ ?_, ?_⟩
  · have hC5 : C 5 = 0 := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp heq4
    by_cases hC2 : C 2 = 0
    · rcases mul_eq_zero.mp (show (a + 1) * C 1 * C 4 = 0 by rw [hC5, hC2] at heq1; linarith)
        with ha1 | hC4
      · rcases mul_eq_zero.mp ha1 with ha | hC1
        · exact Or.inl ⟨by linarith, hC2, hC5⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hC1, hC2, hC5⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hC2, hC4, hC5⟩)))
    · rcases mul_eq_zero.mp (show (a - 1) * C 2 * C 4 = 0 by rw [hC5] at heq2; linarith)
        with ha1 | hC4
      · rcases mul_eq_zero.mp ha1 with ha | hC2'
        · have ha' : a = 1 := by linarith
          exact Or.inr (Or.inl ⟨ha', hC2,
            by rw [eq_div_iff hC2]; rw [ha', hC5] at heq1; linarith, hC5⟩)
        · exact absurd hC2' hC2
      · have h1 : C 2 * C 3 = 0 := by rw [hC4, hC5] at heq1; linarith
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(mul_eq_zero.mp h1).resolve_left hC2, hC4, hC5⟩)))
  · rintro (⟨rfl, h2, h5⟩ | ⟨rfl, h2, h3, h5⟩ | ⟨h1, h2, h5⟩ | ⟨h2, h4, h5⟩ | ⟨h3, h4, h5⟩)
    · simp [h2, h5]
    · simp only [h5, mul_zero, sub_zero, zero_add, h3]
      exact ⟨by field_simp [h2]; ring, by ring, trivial, by norm_num⟩
    · simp [h1, h2, h5]
    · simp [h2, h4, h5]
    · simp [h3, h4, h5]

end TypeTwoSchoutenClassification

/-! ### 4. General `d_π(y_i)`, Case 1 explicit dual complex, and Cases 2–5 commutation -/

section TypeTwoDualComplexCases

/-- General Poisson coboundary action `d_π(y_i) = [π, y_i]_S` for `π = typeTwoBivector a C` on
`TypeTwoLieAlgebra a`. -/
theorem coboundaryOp_typeTwoBivector_on_basis0 (a : ℝ) (C : Fin 6 → ℝ) :
    (fun i : Fin 4 ↦
        coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a))
          (typeTwoBivector a C) (typeTwoY a i)) =
      ![(a * C 4) • typeTwoY12 a + (a * C 5) • typeTwoY13 a,
        (-C 2) • typeTwoY12 a + C 5 • typeTwoY23 a,
        (-C 2) • typeTwoY12 a + (-C 2) • typeTwoY13 a + (-C 4 + C 5) • typeTwoY23 a,
        ((a + 1) * C 0 + C 1) • typeTwoY12 a + ((a + 1) * C 1) • typeTwoY13 a +
          (a * C 2) • typeTwoY14 a + (2 * C 3) • typeTwoY23 a +
          (C 4 + C 5) • typeTwoY24 a + C 5 • typeTwoY34 a] := by
  ext i; fin_cases i
  · dsimp; rw [coboundaryOp_apply, sb_t2_general]
    simp [schouten_typeTwoY_two_one, typeTwoY12_def, typeTwoY13_def]; module
  · dsimp; rw [coboundaryOp_apply, sb_t2_general]
    simp [schouten_typeTwoY_two_one, typeTwoY12_def, typeTwoY23_def]
  · dsimp; rw [coboundaryOp_apply, sb_t2_general]
    simp [schouten_typeTwoY_two_one, typeTwoY12_def, typeTwoY13_def, typeTwoY23_def,
      add_mul, neg_mul]; module
  · dsimp; rw [coboundaryOp_apply, sb_t2_general]
    simp [schouten_typeTwoY_two_one, typeTwoY12_def, typeTwoY13_def, typeTwoY14_def,
      typeTwoY23_def, typeTwoY24_def, typeTwoY34_def, add_mul]; module

private lemma dualCoboundaryOp_typeTwoBivector_on_basis2 (a : ℝ) (C : Fin 6 → ℝ) :
    (fun m : Fin 6 ↦ dualCoboundaryOp (typeTwoBasis a) (typeTwoBivector a C)
        (![typeTwoZ12 a, typeTwoZ13 a, typeTwoZ14 a,
           typeTwoZ23 a, typeTwoZ24 a, typeTwoZ34 a] m)) =
      ![(a * C 4) • typeTwoZ a 0 + (-C 2) • typeTwoZ a 1 + (-C 2) • typeTwoZ a 2 +
          ((a + 1) * C 0 + C 1) • typeTwoZ a 3,
        (a * C 5) • typeTwoZ a 0 + (-C 2) • typeTwoZ a 2 + ((a + 1) * C 1) • typeTwoZ a 3,
        (a * C 2) • typeTwoZ a 3,
        C 5 • typeTwoZ a 1 + (-C 4 + C 5) • typeTwoZ a 2 + (2 * C 3) • typeTwoZ a 3,
        (C 4 + C 5) • typeTwoZ a 3, C 5 • typeTwoZ a 3] := by
  have hd := coboundaryOp_typeTwoBivector_on_basis0 a C
  ext m; fin_cases m <;>
  · dsimp; simp only [typeTwoZ12_def, typeTwoZ13_def, typeTwoZ14_def, typeTwoZ23_def,
      typeTwoZ24_def, typeTwoZ34_def]
    rw [dualCoboundaryOp_t2_pair a (typeTwoBivector_mem_exteriorPower a C), Fin.sum_univ_four]
    simp [congrFun hd 0, congrFun hd 1, congrFun hd 2, congrFun hd 3, typeTwoY12_def,
      typeTwoY13_def, typeTwoY14_def, typeTwoY23_def, typeTwoY24_def, typeTwoY34_def, t2_ep2]

/-- Case 1 Poisson bivector `π = C₁ y_{12} + C₂ y_{13} + C₄ y_{23} + C₅ y_{24}` on
`TypeTwoLieAlgebra (-1)` (`a = -1, C_3 = 0, C_6 = 0`, lines 1689–1692). -/
noncomputable def typeTwoCase1PoissonBivector (C₁ C₂ C₄ C₅ : ℝ) :
    ExteriorAlgebra ℝ (TypeTwoLieAlgebra (-1)) :=
  C₁ • typeTwoY12 (-1) + C₂ • typeTwoY13 (-1) + C₄ • typeTwoY23 (-1) + C₅ • typeTwoY24 (-1)

theorem typeTwoCase1PoissonBivector_def (C₁ C₂ C₄ C₅ : ℝ) :
    typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅ = C₁ • typeTwoY12 (-1) +
      C₂ • typeTwoY13 (-1) + C₄ • typeTwoY23 (-1) + C₅ • typeTwoY24 (-1) := by rfl

theorem typeTwoCase1PoissonBivector_eq_typeTwoBivector (C₁ C₂ C₄ C₅ : ℝ) :
    typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅ = typeTwoBivector (-1) ![C₁, C₂, 0, C₄, C₅, 0] := by
  simp [typeTwoCase1PoissonBivector_def, typeTwoBivector_def]

theorem typeTwoCase1PoissonBivector_mem (C₁ C₂ C₄ C₅ : ℝ) :
    typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅ ∈ ⋀[ℝ]^2 (TypeTwoLieAlgebra (-1)) := by
  rw [typeTwoCase1PoissonBivector_eq_typeTwoBivector]; exact typeTwoBivector_mem_exteriorPower _ _

@[simp, grind =]
theorem schoutenBracket_typeTwoCase1PoissonBivector_self (C₁ C₂ C₄ C₅ : ℝ) :
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra (-1))
      (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
      (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅) = 0 := by
  rw [typeTwoCase1PoissonBivector_eq_typeTwoBivector, schoutenBracket_typeTwoBivector_eq_zero_iff]
  simp

/-- Exterior square `π ∧ π = -2 C₂ C₅ y_{1234}` in Case 1 (line 1693). -/
theorem typeTwoCase1PoissonBivector_mul_self (C₁ C₂ C₄ C₅ : ℝ) :
    typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅ * typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅ =
      (-2 * C₂ * C₅) • typeTwoY1234 (-1) := by
  rw [typeTwoCase1PoissonBivector_def, typeTwoY12_def, typeTwoY13_def, typeTwoY23_def,
    typeTwoY24_def, typeTwoY1234_def]
  simp [add_mul, mul_add, ← mul_assoc]; module

/-- Action of `d_π` on `[y_1, y_2, y_3, y_4]` in Case 1 (lines 1697–1698). -/
theorem coboundaryOp_typeTwoCase1_on_basis0 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun i : Fin 4 ↦
        coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra (-1)))
          (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅) (typeTwoY (-1) i)) =
      ![-C₅ • typeTwoY12 (-1), 0, -C₅ • typeTwoY23 (-1),
        C₂ • typeTwoY12 (-1) + (2 * C₄) • typeTwoY23 (-1) + C₅ • typeTwoY24 (-1)] := by
  rw [typeTwoCase1PoissonBivector_eq_typeTwoBivector]; ext i
  have hi := congrFun (coboundaryOp_typeTwoBivector_on_basis0 (-1) ![C₁, C₂, 0, C₄, C₅, 0]) i
  fin_cases i <;> (dsimp at hi ⊢; rw [hi]; module)

private lemma coboundaryOp_t2_c36_zero_basis1 (a C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 6 ↦
        coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a))
          (typeTwoBivector a ![C₁, C₂, 0, C₄, C₅, 0])
          (![typeTwoY12 a, typeTwoY13 a, typeTwoY14 a,
             typeTwoY23 a, typeTwoY24 a, typeTwoY34 a] m)) =
      ![0, ((a + 1) * C₅) • typeTwoY123 a,
        (-2 * C₄) • typeTwoY123 a + ((a - 1) * C₅) • typeTwoY124 a,
        0, ((a + 1) * C₂) • typeTwoY123 a, (-((a + 1) * C₁ + C₂)) • typeTwoY123 a] := by
  ext m; fin_cases m
  · dsimp; rw [typeTwoY12_def, coboundaryOp_apply, sb_t2_general]; simp [schouten_typeTwoY_two_two]
  · dsimp; rw [typeTwoY13_def, coboundaryOp_apply, sb_t2_general]
    simp [schouten_typeTwoY_two_two, typeTwoY123_def, add_mul, neg_mul]; module
  · dsimp; rw [typeTwoY14_def, coboundaryOp_apply, sb_t2_general]
    simp [schouten_typeTwoY_two_two, typeTwoY123_def, typeTwoY124_def, add_mul, neg_mul]; module
  · dsimp; rw [typeTwoY23_def, coboundaryOp_apply, sb_t2_general]
    simp [schouten_typeTwoY_two_two, add_mul, neg_mul]
  · dsimp; rw [typeTwoY24_def, coboundaryOp_apply, sb_t2_general]
    simp [schouten_typeTwoY_two_two, typeTwoY123_def, add_mul, neg_mul]; module
  · dsimp; rw [typeTwoY34_def, coboundaryOp_apply, sb_t2_general]
    simp [schouten_typeTwoY_two_two, typeTwoY123_def, add_mul, neg_mul]; module

private lemma coboundaryOp_t2_c36_zero_basis2 (a C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 4 ↦
        coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a))
          (typeTwoBivector a ![C₁, C₂, 0, C₄, C₅, 0])
          (![typeTwoY123 a, typeTwoY124 a, typeTwoY134 a, typeTwoY234 a] m)) =
      ![0, 0, (a * C₅) • typeTwoY1234 a, 0] := by
  ext m; fin_cases m
  · dsimp; rw [typeTwoY123_def, coboundaryOp_apply, sb_t2_general]
    simp only [schouten_typeTwoY_two_three]; simp [add_mul, neg_mul, ← mul_assoc]
  · dsimp; rw [typeTwoY124_def, coboundaryOp_apply, sb_t2_general]
    simp only [schouten_typeTwoY_two_three]; simp [add_mul, neg_mul, ← mul_assoc]
  · dsimp; rw [typeTwoY134_def, coboundaryOp_apply, sb_t2_general]
    simp only [schouten_typeTwoY_two_three]
    simp [typeTwoY1234_def, add_mul, neg_mul, ← mul_assoc]; module
  · dsimp; rw [typeTwoY234_def, coboundaryOp_apply, sb_t2_general]
    simp only [schouten_typeTwoY_two_three]; simp [add_mul, neg_mul, ← mul_assoc]

/-- Action of `d_π` on `[y_{12}, y_{13}, y_{14}, y_{23}, y_{24}, y_{34}]` in Case 1
(lines 1700–1702). -/
theorem coboundaryOp_typeTwoCase1_on_basis1 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 6 ↦
        coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra (-1)))
          (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
          (![typeTwoY12 (-1), typeTwoY13 (-1), typeTwoY14 (-1),
             typeTwoY23 (-1), typeTwoY24 (-1), typeTwoY34 (-1)] m)) =
      ![0, 0, (-2 * C₅) • typeTwoY124 (-1) - (2 * C₄) • typeTwoY123 (-1),
        0, 0, -C₂ • typeTwoY123 (-1)] := by
  rw [typeTwoCase1PoissonBivector_eq_typeTwoBivector]; ext m
  have hm := congrFun (coboundaryOp_t2_c36_zero_basis1 (-1) C₁ C₂ C₄ C₅) m
  fin_cases m <;> dsimp at hm ⊢ <;> rw [hm] <;> module

/-- Action of `d_π` on `[y_{123}, y_{124}, y_{134}, y_{234}]` in Case 1 (lines 1704–1705). -/
theorem coboundaryOp_typeTwoCase1_on_basis2 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 4 ↦
        coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra (-1)))
          (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
          (![typeTwoY123 (-1), typeTwoY124 (-1), typeTwoY134 (-1), typeTwoY234 (-1)] m)) =
      ![0, 0, -C₅ • typeTwoY1234 (-1), 0] := by
  simpa [typeTwoCase1PoissonBivector_eq_typeTwoBivector] using
    coboundaryOp_t2_c36_zero_basis2 (-1) C₁ C₂ C₄ C₅

/-- Action of `δ_π` on `z_{1234}` in Case 1 (lines 1709–1710). -/
theorem dualCoboundaryOp_typeTwoCase1_z1234 (C₁ C₂ C₄ C₅ : ℝ) :
    dualCoboundaryOp (typeTwoBasis (-1)) (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
        (typeTwoZ1234 (-1)) = -C₅ • typeTwoZ134 (-1) := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := fin4_vec_eq (coboundaryOp_typeTwoCase1_on_basis2 C₁ C₂ C₄ C₅)
  rw [dualCoboundaryOp_t2_four (-1) (typeTwoCase1PoissonBivector_mem C₁ C₂ C₄ C₅),
    hd0, hd1, hd2, hd3]
  simp only [map_zero, map_smul, smul_eq_mul, zero_smul, zero_add, add_zero,
    typeTwoZ1234_def, typeTwoY1234_def, typeTwoZ_def, typeTwoY_def,
    exteriorPairing_fin4_four (typeTwoBasis (-1)), mul_one]

/-- Action of `δ_π` on `[z_{123}, z_{124}, z_{134}, z_{234}]` in Case 1 (lines 1712–1715). -/
theorem dualCoboundaryOp_typeTwoCase1_on_basis3 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 4 ↦ dualCoboundaryOp (typeTwoBasis (-1))
        (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
        (![typeTwoZ123 (-1), typeTwoZ124 (-1), typeTwoZ134 (-1), typeTwoZ234 (-1)] m)) =
      ![(-2 * C₄) • typeTwoZ14 (-1) - C₂ • typeTwoZ34 (-1),
        (-2 * C₅) • typeTwoZ14 (-1), 0, 0] := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ :=
    fin6_vec_eq (coboundaryOp_typeTwoCase1_on_basis1 C₁ C₂ C₄ C₅)
  ext m; fin_cases m <;>
  · dsimp; simp only [typeTwoZ123_def, typeTwoZ124_def, typeTwoZ134_def, typeTwoZ234_def]
    rw [dualCoboundaryOp_t2_triple (-1) (typeTwoCase1PoissonBivector_mem C₁ C₂ C₄ C₅)]
    simp [hd0, hd1, hd2, hd3, hd4, hd5, typeTwoY123_def, typeTwoY124_def, t2_ep3, sub_eq_add_neg]

/-- Action of `δ_π` on `[z_{12}, z_{13}, z_{14}, z_{23}, z_{24}, z_{34}]` in Case 1
(lines 1717–1719). -/
theorem dualCoboundaryOp_typeTwoCase1_on_basis2 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 6 ↦ dualCoboundaryOp (typeTwoBasis (-1))
        (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
        (![typeTwoZ12 (-1), typeTwoZ13 (-1), typeTwoZ14 (-1),
           typeTwoZ23 (-1), typeTwoZ24 (-1), typeTwoZ34 (-1)] m)) =
      ![C₂ • typeTwoZ (-1) 3 - C₅ • typeTwoZ (-1) 0, 0, 0,
        (2 * C₄) • typeTwoZ (-1) 3 - C₅ • typeTwoZ (-1) 2, C₅ • typeTwoZ (-1) 3, 0] := by
  rw [typeTwoCase1PoissonBivector_eq_typeTwoBivector]
  have hb := dualCoboundaryOp_typeTwoBivector_on_basis2 (-1) ![C₁, C₂, 0, C₄, C₅, 0]
  ext m; have hm := congrFun hb m; fin_cases m <;> (dsimp at hm ⊢; rw [hm]; module)

/-- Action of `δ_π` on `[z_1, z_2, z_3, z_4]` in Case 1 (lines 1721–1722). -/
theorem dualCoboundaryOp_typeTwoCase1_on_basis1 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun i : Fin 4 ↦ dualCoboundaryOp (typeTwoBasis (-1))
        (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅) (typeTwoZ (-1) i)) = ![0, 0, 0, 0] := by
  ext i; fin_cases i <;> exact dualCoboundaryOp_eq_zero_of_mem_exteriorPower_one _
    (typeTwoCase1PoissonBivector_mem C₁ C₂ C₄ C₅) (typeTwoZ_mem_one (-1) _)

/-- Square-zero property `δ_π ∘ₗ δ_π = 0` in Case 1 (line 1724). -/
theorem dualCoboundaryOp_typeTwoCase1_comp_self (C₁ C₂ C₄ C₅ : ℝ) :
    dualCoboundaryOp (typeTwoBasis (-1)) (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅) ∘ₗ
      dualCoboundaryOp (typeTwoBasis (-1)) (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅) = 0 := by
  let _ := dualLie_isAddTorsionFree_real (ExteriorAlgebra ℝ (TypeTwoLieAlgebra (-1)))
  exact dualCoboundaryOp_comp_self (typeTwoBasis (-1))
    (typeTwoCase1PoissonBivector_mem C₁ C₂ C₄ C₅)
    (schoutenBracket_typeTwoCase1PoissonBivector_self C₁ C₂ C₄ C₅)

/-- `d ∘ δ_π` on `z_{1234}` in Case 1 (line 1727). -/
theorem diff_comp_dualCoboundaryOp_typeTwoCase1_z1234 (C₁ C₂ C₄ C₅ : ℝ) :
    ChevalleyEilenberg.diff (typeTwoBasis (-1))
        (dualCoboundaryOp (typeTwoBasis (-1)) (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
          (typeTwoZ1234 (-1))) = 0 := by
  obtain ⟨_, _, h2, _⟩ := fin4_vec_eq (diff_typeTwo_basis3 (-1))
  rw [dualCoboundaryOp_typeTwoCase1_z1234, map_smul, h2, smul_zero]

/-- `δ_π ∘ d` on `z_{1234}` in Case 1 (line 1727). -/
theorem dualCoboundaryOp_comp_diff_typeTwoCase1_z1234 (C₁ C₂ C₄ C₅ : ℝ) :
    dualCoboundaryOp (typeTwoBasis (-1)) (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
        (ChevalleyEilenberg.diff (typeTwoBasis (-1)) (typeTwoZ1234 (-1))) = 0 := by
  rw [diff_typeTwo_z1234, map_zero]

/-- `d ∘ δ_π` on `[z_{123}, z_{124}, z_{134}, z_{234}]` in Case 1 (lines 1729–1730). -/
theorem diff_comp_dualCoboundaryOp_typeTwoCase1_on_basis3 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 4 ↦ ChevalleyEilenberg.diff (typeTwoBasis (-1))
        (dualCoboundaryOp (typeTwoBasis (-1)) (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
          (![typeTwoZ123 (-1), typeTwoZ124 (-1), typeTwoZ134 (-1), typeTwoZ234 (-1)] m))) =
      ![0, 0, 0, 0] := by
  obtain ⟨_, _, hdz14, _, _, hdz34⟩ := fin6_vec_eq (diff_typeTwo_basis2 (-1))
  ext m; rw [congrFun (dualCoboundaryOp_typeTwoCase1_on_basis3 C₁ C₂ C₄ C₅) m]
  fin_cases m <;> simp [hdz14, hdz34]

/-- `δ_π ∘ d` on `[z_{123}, z_{124}, z_{134}, z_{234}]` in Case 1 (lines 1729–1731). -/
theorem dualCoboundaryOp_comp_diff_typeTwoCase1_on_basis3 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 4 ↦ dualCoboundaryOp (typeTwoBasis (-1))
        (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
        (ChevalleyEilenberg.diff (typeTwoBasis (-1))
          (![typeTwoZ123 (-1), typeTwoZ124 (-1), typeTwoZ134 (-1), typeTwoZ234 (-1)] m))) =
      ![C₅ • typeTwoZ134 (-1), 0, 0, 0] := by
  ext m; rw [congrFun (diff_typeTwo_basis3 (-1)) m]
  (fin_cases m <;> simp [dualCoboundaryOp_typeTwoCase1_z1234]); module

/-- `d ∘ δ_π` on `[z_{12}, z_{13}, z_{14}, z_{23}, z_{24}, z_{34}]` in Case 1
(lines 1733–1735). -/
theorem diff_comp_dualCoboundaryOp_typeTwoCase1_on_basis2 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 6 ↦ ChevalleyEilenberg.diff (typeTwoBasis (-1))
        (dualCoboundaryOp (typeTwoBasis (-1)) (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
          (![typeTwoZ12 (-1), typeTwoZ13 (-1), typeTwoZ14 (-1),
             typeTwoZ23 (-1), typeTwoZ24 (-1), typeTwoZ34 (-1)] m))) =
      ![-C₅ • typeTwoZ14 (-1), 0, 0, C₅ • typeTwoZ34 (-1), 0, 0] := by
  ext m; rw [congrFun (dualCoboundaryOp_typeTwoCase1_on_basis2 C₁ C₂ C₄ C₅) m]
  fin_cases m <;> simp

/-- `δ_π ∘ d` on `[z_{12}, z_{13}, z_{14}, z_{23}, z_{24}, z_{34}]` in Case 1
(lines 1733–1737). -/
theorem dualCoboundaryOp_comp_diff_typeTwoCase1_on_basis2 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun m : Fin 6 ↦ dualCoboundaryOp (typeTwoBasis (-1))
        (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
        (ChevalleyEilenberg.diff (typeTwoBasis (-1))
          (![typeTwoZ12 (-1), typeTwoZ13 (-1), typeTwoZ14 (-1),
             typeTwoZ23 (-1), typeTwoZ24 (-1), typeTwoZ34 (-1)] m))) =
      ![0, 0, 0, 0, 0, 0] := by
  obtain ⟨_, _, hδz134, hδz234⟩ :=
    fin4_vec_eq (dualCoboundaryOp_typeTwoCase1_on_basis3 C₁ C₂ C₄ C₅)
  ext m; rw [congrFun (diff_typeTwo_basis2 (-1)) m]
  fin_cases m <;> simp [hδz134, hδz234]

/-- `d ∘ δ_π` on `[z_1, z_2, z_3, z_4]` in Case 1 (lines 1739–1740). -/
theorem diff_comp_dualCoboundaryOp_typeTwoCase1_on_basis1 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun i : Fin 4 ↦ ChevalleyEilenberg.diff (typeTwoBasis (-1))
        (dualCoboundaryOp (typeTwoBasis (-1)) (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
          (typeTwoZ (-1) i))) = ![0, 0, 0, 0] := by
  ext i; rw [congrFun (dualCoboundaryOp_typeTwoCase1_on_basis1 C₁ C₂ C₄ C₅) i]
  fin_cases i <;> simp

/-- `δ_π ∘ d` on `[z_1, z_2, z_3, z_4]` in Case 1 (lines 1739–1740). -/
theorem dualCoboundaryOp_comp_diff_typeTwoCase1_on_basis1 (C₁ C₂ C₄ C₅ : ℝ) :
    (fun i : Fin 4 ↦ dualCoboundaryOp (typeTwoBasis (-1))
        (typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅)
        (ChevalleyEilenberg.diff (typeTwoBasis (-1)) (typeTwoZ (-1) i))) =
      ![0, -C₅ • typeTwoZ (-1) 3, 0, 0] := by
  obtain ⟨_, _, hδz14, _, hδz24, hδz34⟩ :=
    fin6_vec_eq (dualCoboundaryOp_typeTwoCase1_on_basis2 C₁ C₂ C₄ C₅)
  ext i; fin_cases i <;> simp [hδz14, hδz24, hδz34]

private lemma t2_ep_eq_zero {a : ℝ} {ω : T2Dual a} (h : ω = 0) (Y : T2Alg a) :
    ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a) ω Y = 0 := by
  rw [h, map_zero, LinearMap.zero_apply]

/-- Non-commutation `d ∘ₗ δ_π ≠ 0 ∧ δ_π ∘ₗ d ≠ 0` in Case 1 whenever `C₅ ≠ 0` (line 1725). -/
theorem typeTwoCase1_noncomm_of_ne_zero (C₁ C₂ C₄ C₅ : ℝ) (hC₅ : C₅ ≠ 0) :
    let π := typeTwoCase1PoissonBivector C₁ C₂ C₄ C₅
    let δ := dualCoboundaryOp (typeTwoBasis (-1)) π
    let d := ChevalleyEilenberg.diff (typeTwoBasis (-1))
    d ∘ₗ δ ≠ 0 ∧ δ ∘ₗ d ≠ 0 := by
  dsimp only; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h12 := congrFun (diff_comp_dualCoboundaryOp_typeTwoCase1_on_basis2 C₁ C₂ C₄ C₅) 0
    have h0 := LinearMap.congr_fun h (typeTwoZ12 (-1))
    dsimp at h12 h0; rw [h0] at h12
    have h0' : -C₅ = 0 := by
      simpa [typeTwoZ14_def, typeTwoY14_def, t2_ep2] using t2_ep_eq_zero h12.symm (typeTwoY14 (-1))
    exact hC₅ (by linarith)
  · have hz2 := congrFun (dualCoboundaryOp_comp_diff_typeTwoCase1_on_basis1 C₁ C₂ C₄ C₅) 1
    have h0 := LinearMap.congr_fun h (typeTwoZ (-1) 1)
    dsimp at hz2 h0; rw [h0] at hz2
    have hp1 : ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra (-1))
        (typeTwoZ (-1) 3) (typeTwoY (-1) 3) = 1 := by
      rw [typeTwoZ_def, typeTwoY_def, exteriorPairing_fin4_one]; simp
    have h0' : -C₅ = 0 := by simpa [hp1] using t2_ep_eq_zero hz2.symm (typeTwoY (-1) 3)
    exact hC₅ (by linarith)

/-- Case 4 Poisson bivector `π = C₁ y_{12} + C₂ y_{13} + C₄ y_{23}` on `TypeTwoLieAlgebra a`
(`C_3 = C_5 = C_6 = 0`, lines 1682–1683). -/
noncomputable def typeTwoCase4Bivector (a C₁ C₂ C₄ : ℝ) :
    ExteriorAlgebra ℝ (TypeTwoLieAlgebra a) :=
  C₁ • typeTwoY12 a + C₂ • typeTwoY13 a + C₄ • typeTwoY23 a

theorem typeTwoCase4Bivector_def (a C₁ C₂ C₄ : ℝ) :
    typeTwoCase4Bivector a C₁ C₂ C₄ =
      C₁ • typeTwoY12 a + C₂ • typeTwoY13 a + C₄ • typeTwoY23 a := by rfl

theorem typeTwoCase4Bivector_eq_typeTwoBivector (a C₁ C₂ C₄ : ℝ) :
    typeTwoCase4Bivector a C₁ C₂ C₄ = typeTwoBivector a ![C₁, C₂, 0, C₄, 0, 0] := by
  simp [typeTwoCase4Bivector_def, typeTwoBivector_def]

theorem typeTwoCase4Bivector_mem (a C₁ C₂ C₄ : ℝ) :
    typeTwoCase4Bivector a C₁ C₂ C₄ ∈ ⋀[ℝ]^2 (TypeTwoLieAlgebra a) := by
  rw [typeTwoCase4Bivector_eq_typeTwoBivector]; exact typeTwoBivector_mem_exteriorPower _ _

@[simp, grind =]
theorem schoutenBracket_typeTwoCase4Bivector_self (a C₁ C₂ C₄ : ℝ) :
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a)
      (typeTwoCase4Bivector a C₁ C₂ C₄) (typeTwoCase4Bivector a C₁ C₂ C₄) = 0 := by
  rw [typeTwoCase4Bivector_eq_typeTwoBivector, schoutenBracket_typeTwoBivector_eq_zero_iff]; simp

/-- Full double-complex commutation `δ_π ∘ₗ d = 0 ∧ d ∘ₗ δ_π = 0` throughout Case 4
(lines 1745–1746). -/
theorem typeTwoCase4_comm (a C₁ C₂ C₄ : ℝ) :
    let π := typeTwoCase4Bivector a C₁ C₂ C₄
    let δ := dualCoboundaryOp (typeTwoBasis a) π
    let d := ChevalleyEilenberg.diff (typeTwoBasis a)
    δ ∘ₗ d = 0 ∧ d ∘ₗ δ = 0 := by
  dsimp only
  have hπ : typeTwoCase4Bivector a C₁ C₂ C₄ ∈ ⋀[ℝ]^2 (TypeTwoLieAlgebra a) :=
    typeTwoCase4Bivector_mem a C₁ C₂ C₄
  have hd_b0 : (fun i : Fin 4 ↦
      coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a))
        (typeTwoCase4Bivector a C₁ C₂ C₄) (typeTwoY a i)) =
      ![0, 0, 0, ((a + 1) * C₁ + C₂) • typeTwoY12 a +
        ((a + 1) * C₂) • typeTwoY13 a + (2 * C₄) • typeTwoY23 a] := by
    rw [typeTwoCase4Bivector_eq_typeTwoBivector]; ext i
    have hi := congrFun (coboundaryOp_typeTwoBivector_on_basis0 a ![C₁, C₂, 0, C₄, 0, 0]) i
    fin_cases i <;> (dsimp at hi ⊢; rw [hi]; module)
  have hδ_deg2 (i j : Fin 4) :
      dualCoboundaryOp (typeTwoBasis a) (typeTwoCase4Bivector a C₁ C₂ C₄)
        (typeTwoZ a i * typeTwoZ a j) =
      ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a) (typeTwoZ a i * typeTwoZ a j)
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a))
          (typeTwoCase4Bivector a C₁ C₂ C₄) (typeTwoY a 3)) • typeTwoZ a 3 := by
    rw [dualCoboundaryOp_t2_pair a hπ i j, Fin.sum_univ_four]
    simp [congrFun hd_b0 0, congrFun hd_b0 1, congrFun hd_b0 2]
  have hb1 := coboundaryOp_t2_c36_zero_basis1 a C₁ C₂ C₄ 0
  rw [← typeTwoCase4Bivector_eq_typeTwoBivector] at hb1
  obtain ⟨hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5⟩ := fin6_vec_eq hb1
  have hb2 := coboundaryOp_t2_c36_zero_basis2 a C₁ C₂ C₄ 0
  rw [← typeTwoCase4Bivector_eq_typeTwoBivector] at hb2
  obtain ⟨hb2_0, hb2_1, hb2_2, hb2_3⟩ := fin4_vec_eq hb2
  obtain ⟨hdz12, hdz13, hdz14, hdz23, hdz24, hdz34⟩ := fin6_vec_eq (diff_typeTwo_basis2 a)
  obtain ⟨hdz123, hdz124, hdz134, hdz234⟩ := fin4_vec_eq (diff_typeTwo_basis3 a)
  have hδ1234 : dualCoboundaryOp (typeTwoBasis a) (typeTwoCase4Bivector a C₁ C₂ C₄)
      (typeTwoZ1234 a) = 0 := by
    rw [dualCoboundaryOp_t2_four a hπ]; simp [hb2_0, hb2_1, hb2_2, hb2_3]
  refine ⟨t2_dual_linearMap_eq_zero a _ (by simp)
      (fun i ↦ ?_) (fun {i j} hij ↦ ?_) (fun {i j k} hij hjk ↦ ?_) ?_,
    t2_dual_linearMap_eq_zero a _ (by simp)
      (fun i ↦ ?_) (fun {i j} _ ↦ ?_) (fun {i j k} _ _ ↦ ?_) ?_⟩
  · dsimp
    have hδz {r : Fin 4} (hr : r = 0 ∨ r = 1 ∨ r = 2) :
        dualCoboundaryOp (typeTwoBasis a) (typeTwoCase4Bivector a C₁ C₂ C₄)
          (typeTwoZ a r * typeTwoZ a 3) = 0 := by
      rw [hδ_deg2, congrFun hd_b0 3]; rcases hr with rfl | rfl | rfl <;>
        simp [typeTwoY12_def, typeTwoY13_def, typeTwoY23_def, t2_ep2]
    fin_cases i <;> simp [diff_t2z0, diff_t2z1, diff_t2z2, diff_t2z3, typeTwoZ14_def,
      typeTwoZ24_def, typeTwoZ34_def, hδz (Or.inl rfl), hδz (Or.inr (Or.inl rfl)),
      hδz (Or.inr (Or.inr rfl))]
  · dsimp
    have hδ_k3 {u v : Fin 4} (huv : u = 0 ∧ v = 1 ∨ u = 0 ∧ v = 2 ∨ u = 1 ∧ v = 2) :
        dualCoboundaryOp (typeTwoBasis a) (typeTwoCase4Bivector a C₁ C₂ C₄)
          (typeTwoZ a u * typeTwoZ a v * typeTwoZ a 3) = 0 := by
      rw [dualCoboundaryOp_t2_triple a hπ u v 3]
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5, typeTwoY123_def, t2_ep3]
    rcases fin4_lt2_cases hij with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← typeTwoZ12_def, hdz12]; simp [typeTwoZ124_def, typeTwoZ134_def,
        hδ_k3 (Or.inl ⟨rfl, rfl⟩), hδ_k3 (Or.inr (Or.inl ⟨rfl, rfl⟩))]
    · rw [← typeTwoZ13_def, hdz13]; simp [typeTwoZ134_def, hδ_k3 (Or.inr (Or.inl ⟨rfl, rfl⟩))]
    · rw [← typeTwoZ14_def, hdz14, map_zero]
    · rw [← typeTwoZ23_def, hdz23]; simp [typeTwoZ234_def, hδ_k3 (Or.inr (Or.inr ⟨rfl, rfl⟩))]
    · rw [← typeTwoZ24_def, hdz24, map_zero]
    · rw [← typeTwoZ34_def, hdz34, map_zero]
  · dsimp
    rcases fin4_lt3_cases hij hjk with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [← typeTwoZ123_def, hdz123]; simp [hδ1234]
    · rw [← typeTwoZ124_def, hdz124, map_zero]
    · rw [← typeTwoZ134_def, hdz134, map_zero]
    · rw [← typeTwoZ234_def, hdz234, map_zero]
  · dsimp; rw [diff_typeTwo_z1234, map_zero]
  · dsimp; rw [dualCoboundaryOp_eq_zero_of_mem_exteriorPower_one (typeTwoBasis a) hπ
      (typeTwoZ_mem_one a i), map_zero]
  · dsimp; rw [hδ_deg2 i j, map_smul, diff_t2z3, smul_zero]
  · dsimp; rw [dualCoboundaryOp_t2_triple a hπ i j k]
    simp [hb1_0, hb1_1, hb1_3, hdz14, hdz24, hdz34]
  · dsimp; rw [hδ1234, map_zero]

private lemma t2_pairing_dual_y3 (a : ℝ) (C : Fin 6 → ℝ) (Ω : T2Dual a) :
    ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a)
        (dualCoboundaryOp (typeTwoBasis a) (typeTwoBivector a C) Ω) (typeTwoY a 3) =
      ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a) Ω
        (((a + 1) * C 0 + C 1) • (typeTwoY a 0 * typeTwoY a 1) +
         ((a + 1) * C 1) • (typeTwoY a 0 * typeTwoY a 2) +
         (a * C 2) • (typeTwoY a 0 * typeTwoY a 3) + (2 * C 3) • (typeTwoY a 1 * typeTwoY a 2) +
         (C 4 + C 5) • (typeTwoY a 1 * typeTwoY a 3) + C 5 • (typeTwoY a 2 * typeTwoY a 3)) := by
  rw [dualCoboundaryOp_pairing (typeTwoBasis a),
    congrFun (coboundaryOp_typeTwoBivector_on_basis0 a C) 3]; rfl

/-- Non-triviality `δ_π ≠ 0` in Case 4 whenever `(a + 1) * C₁ + C₂ ≠ 0 ∨ (a + 1) * C₂ ≠ 0 ∨
C₄ ≠ 0` (line 1745). -/
theorem typeTwoCase4_ne_zero (a C₁ C₂ C₄ : ℝ)
    (hne : (a + 1) * C₁ + C₂ ≠ 0 ∨ (a + 1) * C₂ ≠ 0 ∨ C₄ ≠ 0) :
    dualCoboundaryOp (typeTwoBasis a) (typeTwoCase4Bivector a C₁ C₂ C₄) ≠ 0 := by
  intro hδ
  have hpair (Ω : T2Dual a) : ExteriorAlgebra.exteriorPairing ℝ (TypeTwoLieAlgebra a) Ω
      (((a + 1) * C₁ + C₂) • (typeTwoY a 0 * typeTwoY a 1) +
        ((a + 1) * C₂) • (typeTwoY a 0 * typeTwoY a 2) +
        (2 * C₄) • (typeTwoY a 1 * typeTwoY a 2)) = 0 := by
    have h := t2_ep_eq_zero (LinearMap.congr_fun hδ Ω) (typeTwoY a 3)
    rw [typeTwoCase4Bivector_eq_typeTwoBivector, t2_pairing_dual_y3] at h; simpa using h
  rcases hne with h1 | h2 | h4
  · exact h1 (by simpa [typeTwoZ12_def, t2_ep2] using hpair (typeTwoZ12 a))
  · exact h2 (by simpa [typeTwoZ13_def, t2_ep2] using hpair (typeTwoZ13 a))
  · have h0 : 2 * C₄ = 0 := by simpa [typeTwoZ23_def, t2_ep2] using hpair (typeTwoZ23 a)
    exact h4 (by linarith)

private lemma t2_eq_zero_of_smul_neg_z34_eq_zero {a r : ℝ} (h : r • (-typeTwoZ34 a) = 0) :
    r = 0 := by
  simpa [typeTwoZ34_def, typeTwoY34_def, t2_ep2] using t2_ep_eq_zero h (typeTwoY34 a)

private lemma t2_d_comp_dual_ne_zero_of_c2_ne_zero {a : ℝ} {C : Fin 6 → ℝ}
    (hC2 : C 2 ≠ 0) (hC5 : C 5 = 0) :
    ChevalleyEilenberg.diff (typeTwoBasis a) ∘ₗ
      dualCoboundaryOp (typeTwoBasis a) (typeTwoBivector a C) ≠ 0 := by
  intro h
  have hδ13 := congrFun (dualCoboundaryOp_typeTwoBivector_on_basis2 a C) 1
  have h0 := LinearMap.congr_fun h (typeTwoZ13 a)
  dsimp at hδ13 h0; rw [hδ13] at h0
  have h0' : (-C 2) • (-typeTwoZ34 a) = 0 := by simpa [hC5, diff_t2z3] using h0
  exact hC2 (by linarith [t2_eq_zero_of_smul_neg_z34_eq_zero h0'])

/-- Non-commutation `δ_π ∘ₗ d ≠ 0 ∧ d ∘ₗ δ_π ≠ 0` in Case 2 (`a = 1, C 2 ≠ 0,
C 3 = C 1 * C 4 / C 2, C 5 = 0`, lines 1676–1677, 1743–1744). -/
theorem typeTwoCase2_noncomm (C : Fin 6 → ℝ) (hC2 : C 2 ≠ 0)
    (hC3 : C 3 = C 1 * C 4 / C 2) (hC5 : C 5 = 0) :
    let π := typeTwoBivector 1 C
    let δ := dualCoboundaryOp (typeTwoBasis 1) π
    let d := ChevalleyEilenberg.diff (typeTwoBasis 1)
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra 1) π π = 0 ∧
    δ ∘ₗ d ≠ 0 ∧ d ∘ₗ δ ≠ 0 := by
  dsimp only
  refine ⟨?_, fun h ↦ ?_, t2_d_comp_dual_ne_zero_of_c2_ne_zero hC2 hC5⟩
  · rw [schoutenBracket_typeTwoBivector_eq_zero_iff]; exact Or.inr (Or.inl ⟨rfl, hC2, hC3, hC5⟩)
  · have h0 := LinearMap.congr_fun h (typeTwoZ 1 0)
    dsimp at h0; rw [diff_t2z0] at h0
    have hp := t2_ep_eq_zero h0 (typeTwoY 1 3); rw [t2_pairing_dual_y3] at hp
    have h0' : -C 2 = 0 := by simpa [typeTwoZ14_def, t2_ep2] using hp
    exact hC2 (by linarith)

/-- Non-commutation `δ_π ∘ₗ d ≠ 0 ∧ d ∘ₗ δ_π ≠ 0` in Case 3 (`C 1 = 0, C 2 = 0, C 5 = 0`,
non-degenerate `C 4 ≠ 0`, lines 1679–1680, 1743–1744). -/
theorem typeTwoCase3_noncomm (a : ℝ) (C : Fin 6 → ℝ) (hC1 : C 1 = 0) (hC2 : C 2 = 0)
    (hC4 : C 4 ≠ 0) (hC5 : C 5 = 0) :
    let π := typeTwoBivector a C
    let δ := dualCoboundaryOp (typeTwoBasis a) π
    let d := ChevalleyEilenberg.diff (typeTwoBasis a)
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a) π π = 0 ∧
    δ ∘ₗ d ≠ 0 ∧ d ∘ₗ δ ≠ 0 := by
  dsimp only
  refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [schoutenBracket_typeTwoBivector_eq_zero_iff]
    exact Or.inr (Or.inr (Or.inl ⟨hC1, hC2, hC5⟩))
  · have h0 := LinearMap.congr_fun h (typeTwoZ a 1)
    dsimp at h0; rw [diff_t2z1] at h0
    have hp := t2_ep_eq_zero h0 (typeTwoY a 3); rw [t2_pairing_dual_y3] at hp
    have h0' : -C 4 = 0 := by simpa [hC5, typeTwoZ24_def, typeTwoZ34_def, t2_ep2] using hp
    exact hC4 (by linarith)
  · have hδ23 := congrFun (dualCoboundaryOp_typeTwoBivector_on_basis2 a C) 3
    have h0 := LinearMap.congr_fun h (typeTwoZ23 a)
    dsimp at hδ23 h0; rw [hδ23] at h0
    have h0' : (-C 4) • (-typeTwoZ34 a) = 0 := by simpa [hC5, diff_t2z3] using h0
    exact hC4 (by linarith [t2_eq_zero_of_smul_neg_z34_eq_zero h0'])

/-- Non-commutation `δ_π ∘ₗ d ≠ 0 ∧ d ∘ₗ δ_π ≠ 0` in Case 5 (`C 3 = 0, C 4 = 0, C 5 = 0`,
non-degenerate `C 2 ≠ 0`, lines 1685–1686, 1743–1744). -/
theorem typeTwoCase5_noncomm (a : ℝ) (C : Fin 6 → ℝ) (hC2 : C 2 ≠ 0) (hC3 : C 3 = 0)
    (hC4 : C 4 = 0) (hC5 : C 5 = 0) :
    let π := typeTwoBivector a C
    let δ := dualCoboundaryOp (typeTwoBasis a) π
    let d := ChevalleyEilenberg.diff (typeTwoBasis a)
    ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a) π π = 0 ∧
    δ ∘ₗ d ≠ 0 ∧ d ∘ₗ δ ≠ 0 := by
  dsimp only
  refine ⟨?_, fun h ↦ ?_, t2_d_comp_dual_ne_zero_of_c2_ne_zero hC2 hC5⟩
  · rw [schoutenBracket_typeTwoBivector_eq_zero_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hC3, hC4, hC5⟩)))
  · obtain ⟨hdz12, _, _, _, _, _⟩ := fin6_vec_eq (diff_typeTwo_basis2 a)
    have h0 := LinearMap.congr_fun h (typeTwoZ12 a)
    dsimp at h0; rw [hdz12] at h0
    have hd34 : coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ (TypeTwoLieAlgebra a))
        (typeTwoBivector a C) (typeTwoY34 a) =
        (-(a + 1) * C 0 - C 1) • (typeTwoY a 0 * typeTwoY a 1 * typeTwoY a 2) +
          (-C 2) • (typeTwoY a 0 * typeTwoY a 1 * typeTwoY a 3) +
          (a * C 2 - C 2) • (typeTwoY a 0 * typeTwoY a 2 * typeTwoY a 3) := by
      rw [typeTwoY34_def, coboundaryOp_apply, sb_t2_general]
      simp only [hC3, hC4, hC5, zero_smul, add_zero, schouten_typeTwoY_two_two]
      simp [add_mul, neg_mul]; module
    have hp := t2_ep_eq_zero h0 (typeTwoY34 a)
    rw [dualCoboundaryOp_pairing (typeTwoBasis a), hd34] at hp
    have h0' : (a + 1) * (-C 2) + (a * C 2 - C 2) = 0 := by
      simpa [typeTwoZ124_def, typeTwoZ134_def, t2_ep3] using hp
    exact hC2 (by linarith)

end TypeTwoDualComplexCases

end Papers.arxiv_2306_17409
