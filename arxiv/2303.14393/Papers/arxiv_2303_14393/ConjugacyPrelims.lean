module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Lucas Callo, George Chen, Yasiru
   Jayasooriya, Leo Li, Jingni Liao, William Liu, Michael Sun, Haibing Wang, "Eigenvalue-less
   matrices from SL$_3(\mathbb{F}_7)$ to PSL$_3(\mathbb{F}_7)$", arXiv:2303.14393 (v1),
   https://arxiv.org/abs/2303.14393. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2303_14393.Defs
public import Papers.arxiv_2303_14393.GroupSizes
public import Papers.arxiv_2303_14393.CharPolyAndScaling
public import Papers.arxiv_2303_14393.EigenvaluesExt

import Mathlib.Algebra.Group.ConjFinite
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Centralizers, Sylow 19-Subgroups, and Conjugacy Class Preliminaries

This module formalizes the centralizer calculations for the representative matrices `matM1`,
`matM2`, and `matM3`, Sylow `19`-subgroup preliminaries and candidate `n₁₉` counts, and general
conjugacy-class invariance and orbit-stabilizer results in `SL(3, ZMod 7)` from
arXiv:2303.14393v1.

## Main declarations

- `Papers.«arxiv-2303.14393».commute_matM1_iff`, `det_commuting_matM1`,
  `matM1Cubic`, `matM1Cubic_sub_one_eq`, `det_commuting_matM1_eq_one_iff`,
  `centralizerRowSolutions`, `centralizerRowCount`, `centralizerSliceCount`,
  `centralizerSliceCount_vals`, `centralizerSliceCount_eq_sum`, `centralizerTableSpec`,
  `centralizerTable_rows_spec`, `centralizerTable_sum_eq`, `no_order2_upper_unitriangular`,
  `natCard_centralizer_matM1`, `centralizer_matM1_eq_zpowers`,
  `centralizer_matM2_eq_centralizer_matM1`, `centralizer_matM3_eq_centralizer_matM1`,
  `natCard_centralizer_matM2`, `natCard_centralizer_matM3`, and `ncard_conjClass_matM1` /
  `ncard_conjClass_matM2` / `ncard_conjClass_matM3`.
- `Papers.«arxiv-2303.14393».natCard_sylow19`, `sylow19_summary_SL3`,
  `dvd_sylow19_candidates`, `inf_eq_bot_of_ne_of_natCard_eq_19`, and
  `mem_range_coe_sylow19_iff`.
- `Papers.«arxiv-2303.14393».trace_eq_of_isConj`, `orderOf_eq_of_isConj`,
  `hasEigenvalue_ext_iff_of_isConj`, `hasNoEigenvalue_iff_of_isConj`,
  `charpoly_eq_of_isConj`, `conjClass_scaleTwo_eq`, `conjClass_scaleFour_eq`,
  `ncard_conjClass_scaleTwo`, `ncard_conjClass_scaleFour`, `isConj_pow`,
  `ncard_conjClass_mul_natCard_centralizer`, `ncard_conjClass_eq_div`, and
  `conjClass_pow_same_size`.

## Source correspondence

- `main.tex` (arXiv:2303.14393v1): Section 3 (lines 580–645),
  Section 7.6–7.7 (lines 1228–1342), and Section 7.13 (lines 2518–2636).
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix
open scoped MatrixGroups

/-! ### Centralizers of `matM1`, `matM2`, and `matM3` -/

private lemma eq_mat3_of_commute_matM1 {S : Matrix (Fin 3) (Fin 3) (ZMod 7)}
    (h : S * matM1.1 = matM1.1 * S) :
    S = mat3 (S 0 0) (S 0 1) (3 * S 0 1 + S 1 0) (S 1 0) (S 0 0 - 3 * S 1 0) (S 0 1)
      (S 0 1) (S 1 0) (S 0 0) := by
  have he : ∀ i j : Fin 3, (S * matM1.1) i j = (matM1.1 * S) i j := fun i j ↦
    congrFun (congrFun h i) j
  have h10 := he 1 0
  have h20 := he 2 0
  have h21 := he 2 1
  have h11 := he 1 1
  have h00 := he 0 0
  have h01 := he 0 1
  simp only [coe_matM1, Matrix.mul_apply, Fin.sum_univ_three, mat3_00, mat3_01, mat3_02,
    mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h10 h20 h21 h11 h00 h01
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22]
  · linear_combination h00 + 3 * h21
  · linear_combination -h01 + 3 * h11
  · exact h10.trans h21
  · exact h21
  · exact h11.symm
  · exact h20

/-- A `3 × 3` matrix over `ZMod 7` commutes with `matM1` iff it has the parametric form
parametrized by `(a, b, d)`. -/
theorem commute_matM1_iff (S : Matrix (Fin 3) (Fin 3) (ZMod 7)) :
    S * matM1.1 = matM1.1 * S ↔
      ∃ a b d : ZMod 7, S = mat3 a b (3 * b + d) d (a - 3 * d) b b d a := by
  constructor
  · intro h
    exact ⟨S 0 0, S 0 1, S 1 0, eq_mat3_of_commute_matM1 h⟩
  · rintro ⟨a, b, d, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_matM1, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Determinant of a matrix commuting with `matM1` in terms of parameters `(a, b, d)`. -/
theorem det_commuting_matM1 (a b d : ZMod 7) :
    (mat3 a b (3 * b + d) d (a - 3 * d) b b d a).det =
      a ^ 3 + b ^ 3 + d ^ 3 - 3 * a ^ 2 * d - 3 * a * b ^ 2 +
        2 * d * b ^ 2 - d ^ 2 * b - 3 * b * a * d := by
  rw [det_mat3]
  have h7 : (7 : ZMod 7) = 0 := by decide
  linear_combination (b ^ 2 * d + b * d ^ 2) * h7

/-- No non-identity upper unitriangular matrix of the given shape in `SL(3, ZMod 7)` has order
dividing `2`. -/
theorem no_order2_upper_unitriangular (x y : ZMod 7) :
    (show SL(3, ZMod 7) from ⟨mat3 1 0 x 0 1 y 0 0 1, by rw [det_mat3]; ring⟩) ^ 2 = 1 →
      x = 0 ∧ y = 0 := by
  intro h
  have h02 : (mat3 1 0 x 0 1 y 0 0 1 * mat3 1 0 x 0 1 y 0 0 1) 0 2 = 0 := by
    have hval := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 2) h
    rw [pow_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide)] at hval
    exact hval
  have h12 : (mat3 1 0 x 0 1 y 0 0 1 * mat3 1 0 x 0 1 y 0 0 1) 1 2 = 0 := by
    have hval := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 1 2) h
    rw [pow_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide)] at hval
    exact hval
  simp only [Matrix.mul_apply, Fin.sum_univ_three, mat3_00, mat3_01, mat3_02,
    mat3_10, mat3_11, mat3_12, mat3_22, zero_mul, add_zero, zero_add, one_mul, mul_one] at h02 h12
  have h2ne : (2 : ZMod 7) ≠ 0 := by decide
  have hx : 2 * x = 0 := by linear_combination h02
  have hy : 2 * y = 0 := by linear_combination h12
  exact ⟨(mul_eq_zero.mp hx).resolve_left h2ne, (mul_eq_zero.mp hy).resolve_left h2ne⟩

/-- Determinant cubic polynomial for matrices commuting with `matM1` in parameters `(a, b, d)`. -/
def matM1Cubic (a b d : ZMod 7) : ZMod 7 :=
  a ^ 3 + b ^ 3 + d ^ 3 - 3 * a ^ 2 * d - 3 * a * b ^ 2 +
    2 * d * b ^ 2 - d ^ 2 * b - 3 * b * a * d

/-- Definitional formula for `matM1Cubic`. -/
lemma matM1Cubic_def (a b d : ZMod 7) :
    matM1Cubic a b d =
      a ^ 3 + b ^ 3 + d ^ 3 - 3 * a ^ 2 * d - 3 * a * b ^ 2 +
        2 * d * b ^ 2 - d ^ 2 * b - 3 * b * a * d := by
  rfl

/-- Rearranged cubic polynomial in `a` (`matM1Cubic a b d - 1`) for the determinant-`1`
centralizer equation in Section 7.13. -/
theorem matM1Cubic_sub_one_eq (a b d : ZMod 7) :
    matM1Cubic a b d - 1 =
      a ^ 3 - 3 * d * a ^ 2 + (-3 * b ^ 2 - 3 * b * d) * a +
        (b ^ 3 + d ^ 3 + 2 * d * b ^ 2 - d ^ 2 * b - 1) := by
  rw [matM1Cubic_def]
  ring

/-- Determinant-`1` condition for a matrix commuting with `matM1` rewritten as a monic cubic
equation in `a`. -/
theorem det_commuting_matM1_eq_one_iff (a b d : ZMod 7) :
    (mat3 a b (3 * b + d) d (a - 3 * d) b b d a).det = 1 ↔
      a ^ 3 - 3 * d * a ^ 2 + (-3 * b ^ 2 - 3 * b * d) * a +
        (b ^ 3 + d ^ 3 + 2 * d * b ^ 2 - d ^ 2 * b - 1) = 0 := by
  rw [det_commuting_matM1, ← matM1Cubic_def, ← sub_eq_zero, matM1Cubic_sub_one_eq]

/-- Solutions `a : ZMod 7` to the centralizer cubic `matM1Cubic a b d = 1` for a fixed `(b, d)`
row. -/
def centralizerRowSolutions (b d : ZMod 7) : Finset (ZMod 7) :=
  Finset.univ.filter fun a : ZMod 7 ↦ matM1Cubic a b d = 1

/-- Definitional formula for `centralizerRowSolutions`. -/
lemma centralizerRowSolutions_def (b d : ZMod 7) :
    centralizerRowSolutions b d = Finset.univ.filter fun a : ZMod 7 ↦ matM1Cubic a b d = 1 := by
  rfl

/-- Number of solutions `a : ZMod 7` to `matM1Cubic a b d = 1` for a fixed `(b, d)` row. -/
def centralizerRowCount (b d : ZMod 7) : ℕ :=
  (centralizerRowSolutions b d).card

/-- Definitional formula for `centralizerRowCount`. -/
lemma centralizerRowCount_def (b d : ZMod 7) :
    centralizerRowCount b d = (centralizerRowSolutions b d).card := by
  rfl

/-- Number of pairs `(a, d)` solving `matM1Cubic a b d = 1` in the `b`-slice of `ZMod 7`. -/
def centralizerSliceCount (b : ZMod 7) : ℕ :=
  (Finset.univ.filter fun ad : ZMod 7 × ZMod 7 ↦ matM1Cubic ad.1 b ad.2 = 1).card

/-- Definitional formula for `centralizerSliceCount`. -/
lemma centralizerSliceCount_def (b : ZMod 7) :
    centralizerSliceCount b =
      (Finset.univ.filter fun ad : ZMod 7 × ZMod 7 ↦ matM1Cubic ad.1 b ad.2 = 1).card := by
  rfl

/-- Exact count of `(a, d)` solutions to `matM1Cubic a b d = 1` for each `b : ZMod 7`. -/
theorem centralizerSliceCount_vals :
    centralizerSliceCount 0 = 12 ∧ centralizerSliceCount 1 = 9 ∧
    centralizerSliceCount 2 = 9 ∧ centralizerSliceCount 3 = 6 ∧
    centralizerSliceCount 4 = 9 ∧ centralizerSliceCount 5 = 6 ∧
    centralizerSliceCount 6 = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [centralizerSliceCount_def]; decide)

/-- Each `b`-slice solution count equals the sum of the seven `centralizerRowCount b d` values. -/
theorem centralizerSliceCount_eq_sum (b : ZMod 7) :
    centralizerSliceCount b = ∑ d : ZMod 7, centralizerRowCount b d := by
  rw [centralizerSliceCount_def, ← Fintype.card_subtype]
  let e : { ad : ZMod 7 × ZMod 7 // matM1Cubic ad.1 b ad.2 = 1 } ≃
      Σ d : ZMod 7, { a : ZMod 7 // matM1Cubic a b d = 1 } :=
    { toFun := fun ⟨⟨a, d⟩, h⟩ ↦ ⟨d, ⟨a, h⟩⟩
      invFun := fun ⟨d, ⟨a, h⟩⟩ ↦ ⟨⟨a, d⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fintype.card_subtype, centralizerRowCount_def, centralizerRowSolutions_def]

/-- Repaired Section 7.13 table giving the cubic coefficients `(c₂, c₁, c₀)` in
`a^3 + c₂ a^2 + c₁ a + c₀` and solution set for all `49` `(b, d)` pairs (with row `(1, 4)`
repaired to `a^3 + 2a^2 + 6a`). -/
def centralizerTableSpec (b d : ZMod 7) : (ZMod 7 × ZMod 7 × ZMod 7) × Finset (ZMod 7) :=
  match b.val, d.val with
  | 0, 0 => ((0, 0, 6), {1, 2, 4})
  | 0, 1 => ((4, 0, 0), {0, 3})
  | 0, 2 => ((1, 0, 0), {0, 6})
  | 0, 3 => ((5, 0, 5), {3})
  | 0, 4 => ((2, 0, 0), {0, 5})
  | 0, 5 => ((6, 0, 5), {5})
  | 0, 6 => ((3, 0, 5), {6})
  | 1, 0 => ((0, 4, 0), {0})
  | 1, 1 => ((4, 1, 2), {2})
  | 1, 2 => ((1, 5, 1), ∅)
  | 1, 3 => ((5, 2, 3), {2})
  | 1, 4 => ((2, 6, 0), {0, 2, 3})
  | 1, 5 => ((6, 3, 5), {6})
  | 1, 6 => ((3, 0, 3), {1, 5})
  | 2, 0 => ((0, 2, 0), {0})
  | 2, 1 => ((4, 3, 0), {0, 4, 6})
  | 2, 2 => ((1, 4, 2), {4})
  | 2, 3 => ((5, 5, 5), {5})
  | 2, 4 => ((2, 6, 1), ∅)
  | 2, 5 => ((6, 0, 3), {2, 3})
  | 2, 6 => ((3, 1, 3), {4})
  | 3, 0 => ((0, 1, 5), {1, 3})
  | 3, 1 => ((4, 6, 0), {0})
  | 3, 2 => ((1, 4, 2), {4})
  | 3, 3 => ((5, 2, 3), {2})
  | 3, 4 => ((2, 0, 2), {4})
  | 3, 5 => ((6, 5, 5), ∅)
  | 3, 6 => ((3, 3, 4), ∅)
  | 4, 0 => ((0, 1, 0), {0})
  | 4, 1 => ((4, 3, 1), ∅)
  | 4, 2 => ((1, 5, 0), {0, 1, 5})
  | 4, 3 => ((5, 0, 3), {4, 6})
  | 4, 4 => ((2, 2, 2), {1})
  | 4, 5 => ((6, 4, 3), {1})
  | 4, 6 => ((3, 6, 5), {3})
  | 5, 0 => ((0, 2, 5), {4, 5})
  | 5, 1 => ((4, 1, 2), {2})
  | 5, 2 => ((1, 0, 2), {2})
  | 5, 3 => ((5, 6, 4), ∅)
  | 5, 4 => ((2, 5, 0), {0})
  | 5, 5 => ((6, 4, 3), {1})
  | 5, 6 => ((3, 3, 5), ∅)
  | 6, 0 => ((0, 4, 5), {2, 6})
  | 6, 1 => ((4, 0, 2), {1})
  | 6, 2 => ((1, 3, 0), {0})
  | 6, 3 => ((5, 6, 5), ∅)
  | 6, 4 => ((2, 2, 2), {1})
  | 6, 5 => ((6, 5, 4), ∅)
  | 6, 6 => ((3, 1, 3), {4})
  | _, _ => ((0, 0, 0), ∅)

/-- Definitional formula for `centralizerTableSpec`. -/
lemma centralizerTableSpec_def (b d : ZMod 7) :
    centralizerTableSpec b d =
      match b.val, d.val with
      | 0, 0 => ((0, 0, 6), {1, 2, 4})
      | 0, 1 => ((4, 0, 0), {0, 3})
      | 0, 2 => ((1, 0, 0), {0, 6})
      | 0, 3 => ((5, 0, 5), {3})
      | 0, 4 => ((2, 0, 0), {0, 5})
      | 0, 5 => ((6, 0, 5), {5})
      | 0, 6 => ((3, 0, 5), {6})
      | 1, 0 => ((0, 4, 0), {0})
      | 1, 1 => ((4, 1, 2), {2})
      | 1, 2 => ((1, 5, 1), ∅)
      | 1, 3 => ((5, 2, 3), {2})
      | 1, 4 => ((2, 6, 0), {0, 2, 3})
      | 1, 5 => ((6, 3, 5), {6})
      | 1, 6 => ((3, 0, 3), {1, 5})
      | 2, 0 => ((0, 2, 0), {0})
      | 2, 1 => ((4, 3, 0), {0, 4, 6})
      | 2, 2 => ((1, 4, 2), {4})
      | 2, 3 => ((5, 5, 5), {5})
      | 2, 4 => ((2, 6, 1), ∅)
      | 2, 5 => ((6, 0, 3), {2, 3})
      | 2, 6 => ((3, 1, 3), {4})
      | 3, 0 => ((0, 1, 5), {1, 3})
      | 3, 1 => ((4, 6, 0), {0})
      | 3, 2 => ((1, 4, 2), {4})
      | 3, 3 => ((5, 2, 3), {2})
      | 3, 4 => ((2, 0, 2), {4})
      | 3, 5 => ((6, 5, 5), ∅)
      | 3, 6 => ((3, 3, 4), ∅)
      | 4, 0 => ((0, 1, 0), {0})
      | 4, 1 => ((4, 3, 1), ∅)
      | 4, 2 => ((1, 5, 0), {0, 1, 5})
      | 4, 3 => ((5, 0, 3), {4, 6})
      | 4, 4 => ((2, 2, 2), {1})
      | 4, 5 => ((6, 4, 3), {1})
      | 4, 6 => ((3, 6, 5), {3})
      | 5, 0 => ((0, 2, 5), {4, 5})
      | 5, 1 => ((4, 1, 2), {2})
      | 5, 2 => ((1, 0, 2), {2})
      | 5, 3 => ((5, 6, 4), ∅)
      | 5, 4 => ((2, 5, 0), {0})
      | 5, 5 => ((6, 4, 3), {1})
      | 5, 6 => ((3, 3, 5), ∅)
      | 6, 0 => ((0, 4, 5), {2, 6})
      | 6, 1 => ((4, 0, 2), {1})
      | 6, 2 => ((1, 3, 0), {0})
      | 6, 3 => ((5, 6, 5), ∅)
      | 6, 4 => ((2, 2, 2), {1})
      | 6, 5 => ((6, 5, 4), ∅)
      | 6, 6 => ((3, 1, 3), {4})
      | _, _ => ((0, 0, 0), ∅) := by
  rfl

private lemma forall_zmod7_of_vals {P : ZMod 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ b : ZMod 7, P b := by
  intro b
  fin_cases b
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- All `49` rows of the Section 7.13 centralizer table satisfy the specified monic cubic
polynomial (repaired at `(1, 4)` to `a^3 + 2a^2 + 6a`) and exact solution sets `a : ZMod 7`. -/
theorem centralizerTable_rows_spec :
    (∀ b a d : ZMod 7,
      matM1Cubic a b d - 1 =
        a ^ 3 + (centralizerTableSpec b d).1.1 * a ^ 2 +
          (centralizerTableSpec b d).1.2.1 * a + (centralizerTableSpec b d).1.2.2) ∧
    (∀ b d : ZMod 7, centralizerRowSolutions b d = (centralizerTableSpec b d).2) := by
  refine ⟨?_, ?_⟩
  · refine forall_zmod7_of_vals ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [matM1Cubic_def, centralizerTableSpec_def]
        decide
  · refine forall_zmod7_of_vals ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [centralizerRowSolutions_def, matM1Cubic_def, centralizerTableSpec_def]
        decide

/-- The sum of the solution counts across all `49` `(b, d)` rows of the Section 7.13 table
equals `57`. -/
theorem centralizerTable_sum_eq :
    (∑ bd : ZMod 7 × ZMod 7, centralizerRowCount bd.1 bd.2) = 57 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← centralizerSliceCount_eq_sum]
  have huniv : (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  have hsum : (∑ b : ZMod 7, centralizerSliceCount b) =
      centralizerSliceCount 0 + centralizerSliceCount 1 + centralizerSliceCount 2 +
        centralizerSliceCount 3 + centralizerSliceCount 4 + centralizerSliceCount 5 +
        centralizerSliceCount 6 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum, centralizerSliceCount_vals.1, centralizerSliceCount_vals.2.1,
    centralizerSliceCount_vals.2.2.1, centralizerSliceCount_vals.2.2.2.1,
    centralizerSliceCount_vals.2.2.2.2.1, centralizerSliceCount_vals.2.2.2.2.2.1,
    centralizerSliceCount_vals.2.2.2.2.2.2]

private lemma coe_commute_of_mem_centralizer {M : SL(3, ZMod 7)}
    (hM : M ∈ Subgroup.centralizer ({matM1} : Set SL(3, ZMod 7))) :
    M.1 * matM1.1 = matM1.1 * M.1 := by
  have h : M * matM1 = matM1 * M := Subgroup.mem_centralizer_singleton_iff.mp hM
  simpa [Matrix.SpecialLinearGroup.coe_mul] using congrArg (fun X : SL(3, ZMod 7) ↦ X.1) h

/-- The centralizer of `matM1` in `SL(3, ZMod 7)` has cardinality `57`. -/
theorem natCard_centralizer_matM1 :
    Nat.card (Subgroup.centralizer ({matM1} : Set SL(3, ZMod 7))) = 57 := by
  classical
  let e₁ : Subgroup.centralizer ({matM1} : Set SL(3, ZMod 7)) ≃
      { p : ZMod 7 × ZMod 7 × ZMod 7 // matM1Cubic p.1 p.2.1 p.2.2 = 1 } :=
    { toFun := fun M ↦
        ⟨(M.1.1 0 0, M.1.1 0 1, M.1.1 1 0), by
          have hcomm := coe_commute_of_mem_centralizer M.2
          have hdet : (mat3 (M.1.1 0 0) (M.1.1 0 1) (3 * M.1.1 0 1 + M.1.1 1 0) (M.1.1 1 0)
              (M.1.1 0 0 - 3 * M.1.1 1 0) (M.1.1 0 1) (M.1.1 0 1) (M.1.1 1 0) (M.1.1 0 0)).det =
              1 := by
            rw [← eq_mat3_of_commute_matM1 hcomm]
            exact M.1.2
          rw [det_commuting_matM1] at hdet
          exact hdet⟩
      invFun := fun ⟨⟨a, b, d⟩, h⟩ ↦
        ⟨⟨mat3 a b (3 * b + d) d (a - 3 * d) b b d a, by
            rw [det_commuting_matM1]; exact h⟩,
          Subgroup.mem_centralizer_singleton_iff.mpr
            (Subtype.ext ((commute_matM1_iff _).mpr ⟨a, b, d, rfl⟩))⟩
      left_inv := fun M ↦
        Subtype.ext (Subtype.ext
          (eq_mat3_of_commute_matM1 (coe_commute_of_mem_centralizer M.2)).symm)
      right_inv := fun ⟨⟨a, b, d⟩, _⟩ ↦
        Subtype.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp))) }
  let e₂ : { p : ZMod 7 × ZMod 7 × ZMod 7 // matM1Cubic p.1 p.2.1 p.2.2 = 1 } ≃
      Σ b : ZMod 7, { ad : ZMod 7 × ZMod 7 // matM1Cubic ad.1 b ad.2 = 1 } :=
    { toFun := fun ⟨⟨a, b, d⟩, h⟩ ↦ ⟨b, ⟨(a, d), h⟩⟩
      invFun := fun ⟨b, ⟨⟨a, d⟩, h⟩⟩ ↦ ⟨(a, b, d), h⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hslice (b : ZMod 7) :
      Fintype.card { ad : ZMod 7 × ZMod 7 // matM1Cubic ad.1 b ad.2 = 1 } =
        centralizerSliceCount b := by
    rw [Fintype.card_subtype, centralizerSliceCount_def]
  simp_rw [hslice]
  have huniv : (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  have hsum : (∑ b : ZMod 7, centralizerSliceCount b) =
      centralizerSliceCount 0 + centralizerSliceCount 1 + centralizerSliceCount 2 +
        centralizerSliceCount 3 + centralizerSliceCount 4 + centralizerSliceCount 5 +
        centralizerSliceCount 6 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum, centralizerSliceCount_vals.1, centralizerSliceCount_vals.2.1,
    centralizerSliceCount_vals.2.2.1, centralizerSliceCount_vals.2.2.2.1,
    centralizerSliceCount_vals.2.2.2.2.1, centralizerSliceCount_vals.2.2.2.2.2.1,
    centralizerSliceCount_vals.2.2.2.2.2.2]

/-- The centralizer of `matM1` in `SL(3, ZMod 7)` is precisely the cyclic subgroup generated by
`matM1`. -/
theorem centralizer_matM1_eq_zpowers :
    Subgroup.centralizer ({matM1} : Set SL(3, ZMod 7)) = Subgroup.zpowers matM1 := by
  have hle : Subgroup.zpowers matM1 ≤ Subgroup.centralizer ({matM1} : Set SL(3, ZMod 7)) :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have hord1 : orderOf matM1 = 57 :=
    orderOf_matM1_eq_57_of_orderOf_matM2_eq_19
      (orderOf_eq_19_of_mem_classSet_0_2 matM2_mem_classSet)
  have hcard_zp : Nat.card (Subgroup.zpowers matM1) = 57 := by
    rw [Nat.card_zpowers, hord1]
  have hcard_c : Nat.card (Subgroup.centralizer ({matM1} : Set SL(3, ZMod 7))) = 57 :=
    natCard_centralizer_matM1
  exact (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm

/-- `matM2` has the same centralizer in `SL(3, ZMod 7)` as `matM1`. -/
theorem centralizer_matM2_eq_centralizer_matM1 :
    Subgroup.centralizer ({matM2} : Set SL(3, ZMod 7)) =
      Subgroup.centralizer ({matM1} : Set SL(3, ZMod 7)) := by
  ext X
  simp only [Subgroup.mem_centralizer_singleton_iff, matM2_def]
  have hcomm : scalarTwo * X = X * scalarTwo := commute_scalarTwo X
  constructor <;> intro h
  · apply mul_left_cancel (a := scalarTwo)
    calc
      scalarTwo * (X * matM1) = (scalarTwo * X) * matM1 := by rw [mul_assoc]
      _ = (X * scalarTwo) * matM1 := by rw [hcomm]
      _ = X * (scalarTwo * matM1) := by rw [mul_assoc]
      _ = scalarTwo * matM1 * X := h
      _ = scalarTwo * (matM1 * X) := by rw [mul_assoc]
  · calc
      X * (scalarTwo * matM1) = (X * scalarTwo) * matM1 := by rw [← mul_assoc]
      _ = (scalarTwo * X) * matM1 := by rw [hcomm]
      _ = scalarTwo * (X * matM1) := by rw [mul_assoc]
      _ = scalarTwo * (matM1 * X) := by rw [h]
      _ = scalarTwo * matM1 * X := by rw [← mul_assoc]

/-- `matM3` has the same centralizer in `SL(3, ZMod 7)` as `matM1`. -/
theorem centralizer_matM3_eq_centralizer_matM1 :
    Subgroup.centralizer ({matM3} : Set SL(3, ZMod 7)) =
      Subgroup.centralizer ({matM1} : Set SL(3, ZMod 7)) := by
  ext X
  simp only [Subgroup.mem_centralizer_singleton_iff, matM3_def]
  have hcomm : scalarFour * X = X * scalarFour := commute_scalarFour X
  constructor <;> intro h
  · apply mul_left_cancel (a := scalarFour)
    calc
      scalarFour * (X * matM1) = (scalarFour * X) * matM1 := by rw [mul_assoc]
      _ = (X * scalarFour) * matM1 := by rw [hcomm]
      _ = X * (scalarFour * matM1) := by rw [mul_assoc]
      _ = scalarFour * matM1 * X := h
      _ = scalarFour * (matM1 * X) := by rw [mul_assoc]
  · calc
      X * (scalarFour * matM1) = (X * scalarFour) * matM1 := by rw [← mul_assoc]
      _ = (scalarFour * X) * matM1 := by rw [hcomm]
      _ = scalarFour * (X * matM1) := by rw [mul_assoc]
      _ = scalarFour * (matM1 * X) := by rw [h]
      _ = scalarFour * matM1 * X := by rw [← mul_assoc]

/-- The centralizer of `matM2` in `SL(3, ZMod 7)` has cardinality `57`. -/
theorem natCard_centralizer_matM2 :
    Nat.card (Subgroup.centralizer ({matM2} : Set SL(3, ZMod 7))) = 57 := by
  rw [centralizer_matM2_eq_centralizer_matM1, natCard_centralizer_matM1]

/-- The centralizer of `matM3` in `SL(3, ZMod 7)` has cardinality `57`. -/
theorem natCard_centralizer_matM3 :
    Nat.card (Subgroup.centralizer ({matM3} : Set SL(3, ZMod 7))) = 57 := by
  rw [centralizer_matM3_eq_centralizer_matM1, natCard_centralizer_matM1]

/-! ### Sylow 19-subgroups and `n₁₉` candidates -/

private lemma factorization_natCard_SL3F7_19 :
    (Nat.card SL(3, ZMod 7)).factorization 19 = 1 := by
  rw [natCard_SL3F7]
  rw [Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide)]
  simp only [Finsupp.coe_add, Pi.add_apply]
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp19 : Nat.Prime 19 := by decide
  rw [hp2.factorization_pow, hp3.factorization_pow, hp7.factorization_pow, hp19.factorization]
  simp

/-- Every Sylow `19`-subgroup of `SL(3, ZMod 7)` has cardinality `19`. -/
theorem natCard_sylow19 (P : Sylow 19 SL(3, ZMod 7)) : Nat.card P = 19 := by
  rw [P.card_eq_multiplicity, factorization_natCard_SL3F7_19, pow_one]

/-- Summary of Sylow's three theorems specialized to `p = 19` in `SL(3, ZMod 7)`. -/
theorem sylow19_summary_SL3 :
    (∃ P : Sylow 19 SL(3, ZMod 7), Nat.card P = 19) ∧
    (∀ P Q : Sylow 19 SL(3, ZMod 7), ∃ g : SL(3, ZMod 7), g • P = Q) ∧
    Nat.card (Sylow 19 SL(3, ZMod 7)) ≡ 1 [MOD 19] ∧
    Nat.card (Sylow 19 SL(3, ZMod 7)) ∣ 2 ^ 5 * 3 ^ 3 * 7 ^ 3 ∧
    ∀ P : Sylow 19 SL(3, ZMod 7),
      Nat.card (Sylow 19 SL(3, ZMod 7)) =
        (Subgroup.normalizer (P : Set SL(3, ZMod 7))).index := by
  let P₀ : Sylow 19 SL(3, ZMod 7) := Classical.arbitrary _
  refine ⟨⟨P₀, natCard_sylow19 P₀⟩,
    fun P Q ↦ MulAction.exists_smul_eq SL(3, ZMod 7) P Q,
    card_sylow_modEq_one 19 SL(3, ZMod 7), ?_, fun P ↦ P.card_eq_index_normalizer⟩
  have hmul : P₀.1.index * Nat.card P₀ = Nat.card SL(3, ZMod 7) := Subgroup.index_mul_card P₀.1
  rw [natCard_sylow19 P₀, natCard_SL3F7] at hmul
  have hidx : P₀.1.index = 2 ^ 5 * 3 ^ 3 * 7 ^ 3 := Nat.mul_right_cancel (by decide) hmul
  exact hidx ▸ P₀.card_dvd_index

private lemma exists_pow_mul_dvd {p m : ℕ} (hp : p.Prime) (hcop : p.Coprime m) :
    ∀ (e n : ℕ), n ∣ p ^ e * m → ∃ a ≤ e, ∃ k, k ∣ m ∧ n = p ^ a * k
  | 0, n, hdvd => ⟨0, le_rfl, n, by simpa using hdvd, by simp⟩
  | e + 1, n, hdvd => by
    by_cases hpn : p ∣ n
    · rcases hpn with ⟨n', rfl⟩
      have hdvd' : n' ∣ p ^ e * m := by
        rw [pow_succ', mul_assoc] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
      rcases exists_pow_mul_dvd hp hcop e n' hdvd' with ⟨a, ha, k, hk, rfl⟩
      exact ⟨a + 1, Nat.succ_le_succ ha, k, hk, by rw [pow_succ', mul_assoc]⟩
    · have hcopn : p.Coprime n := hp.coprime_iff_not_dvd.mpr hpn
      have hdvd_m : n ∣ m := (hcopn.pow_left (e + 1)).symm.dvd_of_dvd_mul_left hdvd
      exact ⟨0, Nat.zero_le _, n, hdvd_m, by simp⟩

/-- Any divisor `n` of `2 ^ 5 * 3 ^ 3 * 7 ^ 3` satisfying `n ≡ 1 [MOD 19]` is one of the six
candidate values for `n₁₉`. -/
theorem dvd_sylow19_candidates {n : ℕ} (hmod : n % 19 = 1) (hdvd : n ∣ 2 ^ 5 * 3 ^ 3 * 7 ^ 3) :
    n = 1 ∨ n = 2 ^ 5 * 3 ∨ n = 7 ^ 3 ∨ n = 2 ^ 4 * 3 ^ 2 * 7 ∨
      n = 2 ^ 3 * 3 ^ 3 * 7 ^ 2 ∨ n = 2 ^ 5 * 3 * 7 ^ 3 := by
  have hdvd' : n ∣ 2 ^ 5 * (3 ^ 3 * 7 ^ 3) := by rwa [← mul_assoc]
  rcases exists_pow_mul_dvd (by decide : Nat.Prime 2) (by decide : Nat.Coprime 2 (3 ^ 3 * 7 ^ 3))
      5 n hdvd' with ⟨a, ha, k₁, hk₁, rfl⟩
  rcases exists_pow_mul_dvd (by decide : Nat.Prime 3) (by decide : Nat.Coprime 3 (7 ^ 3))
      3 k₁ hk₁ with ⟨b, hb, k₂, hk₂, rfl⟩
  rcases exists_pow_mul_dvd (by decide : Nat.Prime 7) (by decide : Nat.Coprime 7 1)
      3 k₂ (by simpa using hk₂) with ⟨c, hc, k₃, hk₃, rfl⟩
  rw [Nat.dvd_one] at hk₃
  subst hk₃
  simp only [mul_one, ← mul_assoc] at hmod ⊢
  have hfin : ∀ a : Fin 6, ∀ b : Fin 4, ∀ c : Fin 4,
      (2 ^ a.1 * 3 ^ b.1 * 7 ^ c.1) % 19 = 1 →
      2 ^ a.1 * 3 ^ b.1 * 7 ^ c.1 = 1 ∨
      2 ^ a.1 * 3 ^ b.1 * 7 ^ c.1 = 2 ^ 5 * 3 ∨
      2 ^ a.1 * 3 ^ b.1 * 7 ^ c.1 = 7 ^ 3 ∨
      2 ^ a.1 * 3 ^ b.1 * 7 ^ c.1 = 2 ^ 4 * 3 ^ 2 * 7 ∨
      2 ^ a.1 * 3 ^ b.1 * 7 ^ c.1 = 2 ^ 3 * 3 ^ 3 * 7 ^ 2 ∨
      2 ^ a.1 * 3 ^ b.1 * 7 ^ c.1 = 2 ^ 5 * 3 * 7 ^ 3 := by
    decide
  exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hmod

/-- Any two distinct subgroups of `SL(3, ZMod 7)` of order `19` intersect trivially. -/
theorem inf_eq_bot_of_ne_of_natCard_eq_19 {G H : Subgroup SL(3, ZMod 7)} (hne : G ≠ H)
    (hG : Nat.card G = 19) (hH : Nat.card H = 19) : G ⊓ H = ⊥ := by
  have hdvd : Nat.card (G ⊓ H : Subgroup SL(3, ZMod 7)) ∣ 19 :=
    hG ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime (Fact.out : Nat.Prime 19)).mp hdvd with h1 | h19
  · exact Subgroup.card_eq_one.mp h1
  · have hEqG : G ⊓ H = G := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
    have hEqH : G ⊓ H = H := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
    exact absurd (hEqG.symm.trans hEqH) hne

/-- The Sylow `19`-subgroups of `SL(3, ZMod 7)` are precisely the subgroups of cardinality
`19`. -/
theorem mem_range_coe_sylow19_iff (P : Subgroup SL(3, ZMod 7)) :
    (∃ S : Sylow 19 SL(3, ZMod 7), (S : Subgroup SL(3, ZMod 7)) = P) ↔ Nat.card P = 19 := by
  constructor
  · rintro ⟨S, rfl⟩
    exact natCard_sylow19 S
  · intro hP
    have hcard : Nat.card P = 19 ^ (Nat.card SL(3, ZMod 7)).factorization 19 := by
      rw [factorization_natCard_SL3F7_19, pow_one, hP]
    exact ⟨Sylow.ofCard P hcard, Sylow.coe_ofCard P hcard⟩

/-! ### Conjugacy class preliminaries -/

/-- Conjugate matrices in `SL(3, ZMod 7)` have equal traces. -/
theorem trace_eq_of_isConj {A B : SL(3, ZMod 7)} (h : IsConj A B) :
    Matrix.trace A.1 = Matrix.trace B.1 := by
  rcases isConj_iff.mp h with ⟨C, rfl⟩
  have hinv : (C⁻¹).1 * C.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc
    Matrix.trace A.1 = Matrix.trace (((C⁻¹).1 * C.1) * A.1) := by rw [hinv, one_mul]
    _ = Matrix.trace ((C⁻¹).1 * (C.1 * A.1)) := by rw [mul_assoc]
    _ = Matrix.trace ((C.1 * A.1) * (C⁻¹).1) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (C * A * C⁻¹).1 := by simp [Matrix.SpecialLinearGroup.coe_mul]

/-- Conjugate matrices in `SL(3, ZMod 7)` have the same order. -/
theorem orderOf_eq_of_isConj {A B : SL(3, ZMod 7)} (h : IsConj A B) :
    orderOf A = orderOf B := by
  rcases isConj_iff.mp h with ⟨C, rfl⟩
  exact ((MulAut.conj C).orderOf_eq A).symm

private lemma hasEigenvalue_ext_of_isConj {A B : SL(3, ZMod 7)} (h : IsConj A B)
    (lam : GaloisField 7 3) (hA : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix A)) lam) :
    Module.End.HasEigenvalue (Matrix.toLin' (extMatrix B)) lam := by
  rcases isConj_iff.mp h with ⟨C, rfl⟩
  obtain ⟨v, hv⟩ := hA.exists_hasEigenvector
  have hv_mul : extMatrix A *ᵥ v = lam • v := by
    simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  have hcc : extMatrix C⁻¹ *ᵥ (extMatrix C *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← extMatrix_mul, inv_mul_cancel, extMatrix_one, Matrix.one_mulVec]
  have hw0 : extMatrix C *ᵥ v ≠ 0 := by
    intro h0
    have h1 : extMatrix C⁻¹ *ᵥ (extMatrix C *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [hcc] at h1
    exact hv.2 h1
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw0⟩
  rw [Matrix.toLin'_apply]
  calc
    extMatrix (C * A * C⁻¹) *ᵥ (extMatrix C *ᵥ v)
        = (extMatrix C * extMatrix A * extMatrix C⁻¹) *ᵥ (extMatrix C *ᵥ v) := by
          simp only [extMatrix_mul]
    _ = (extMatrix C * extMatrix A) *ᵥ (extMatrix C⁻¹ *ᵥ (extMatrix C *ᵥ v)) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (extMatrix C * extMatrix A) *ᵥ v := by rw [hcc]
    _ = extMatrix C *ᵥ (extMatrix A *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
    _ = extMatrix C *ᵥ (lam • v) := by rw [hv_mul]
    _ = lam • (extMatrix C *ᵥ v) := Matrix.mulVec_smul _ _ _

/-- Conjugate matrices in `SL(3, ZMod 7)` have the same eigenvalues over `GaloisField 7 3`. -/
theorem hasEigenvalue_ext_iff_of_isConj {A B : SL(3, ZMod 7)} (h : IsConj A B)
    (lam : GaloisField 7 3) :
    Module.End.HasEigenvalue (Matrix.toLin' (extMatrix A)) lam ↔
      Module.End.HasEigenvalue (Matrix.toLin' (extMatrix B)) lam :=
  ⟨hasEigenvalue_ext_of_isConj h lam, hasEigenvalue_ext_of_isConj h.symm lam⟩

private lemma hasEigenvalue_zmod_of_isConj {A B : SL(3, ZMod 7)} (h : IsConj A B) (μ : ZMod 7)
    (hA : Module.End.HasEigenvalue (Matrix.toLin' A.1) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' B.1) μ := by
  rcases isConj_iff.mp h with ⟨C, rfl⟩
  obtain ⟨v, hv⟩ := hA.exists_hasEigenvector
  have hv_mul : A.1 *ᵥ v = μ • v := by
    simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  have hcc : (C⁻¹).1 *ᵥ (C.1 *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have hw0 : C.1 *ᵥ v ≠ 0 := by
    intro h0
    have h1 : (C⁻¹).1 *ᵥ (C.1 *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [hcc] at h1
    exact hv.2 h1
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw0⟩
  rw [Matrix.toLin'_apply]
  calc
    (C * A * C⁻¹).1 *ᵥ (C.1 *ᵥ v)
        = (C.1 * A.1 * (C⁻¹).1) *ᵥ (C.1 *ᵥ v) := by
          simp only [Matrix.SpecialLinearGroup.coe_mul]
    _ = (C.1 * A.1) *ᵥ ((C⁻¹).1 *ᵥ (C.1 *ᵥ v)) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (C.1 * A.1) *ᵥ v := by rw [hcc]
    _ = C.1 *ᵥ (A.1 *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
    _ = C.1 *ᵥ (μ • v) := by rw [hv_mul]
    _ = μ • (C.1 *ᵥ v) := Matrix.mulVec_smul _ _ _

/-- Conjugate matrices in `SL(3, ZMod 7)` agree on `HasNoEigenvalue`. -/
theorem hasNoEigenvalue_iff_of_isConj {A B : SL(3, ZMod 7)} (h : IsConj A B) :
    HasNoEigenvalue A ↔ HasNoEigenvalue B := by
  simp only [hasNoEigenvalue_def]
  constructor
  · intro hA μ hB
    exact hA μ (hasEigenvalue_zmod_of_isConj h.symm μ hB)
  · intro hB μ hA
    exact hB μ (hasEigenvalue_zmod_of_isConj h μ hA)

/-- Conjugate matrices in `SL(3, ZMod 7)` have equal characteristic polynomials. -/
theorem charpoly_eq_of_isConj {A B : SL(3, ZMod 7)} (h : IsConj A B) :
    A.1.charpoly = B.1.charpoly := by
  rcases isConj_iff.mp h with ⟨C, rfl⟩
  have hinv : (C⁻¹).1 * C.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc
    A.1.charpoly = (((C⁻¹).1 * C.1) * A.1).charpoly := by rw [hinv, one_mul]
    _ = ((C⁻¹).1 * (C.1 * A.1)).charpoly := by rw [mul_assoc]
    _ = ((C.1 * A.1) * (C⁻¹).1).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (C * A * C⁻¹).1.charpoly := by simp [Matrix.SpecialLinearGroup.coe_mul]

private lemma conjClass_center_mul_eq {Z : SL(3, ZMod 7)}
    (hZ : Z ∈ Subgroup.center SL(3, ZMod 7)) (A : SL(3, ZMod 7)) :
    (fun M ↦ Z * M) '' (ConjClasses.mk A).carrier = (ConjClasses.mk (Z * A)).carrier := by
  have hcomm : ∀ C : SL(3, ZMod 7), Commute Z C := fun C ↦
    (Subgroup.mem_center_iff.mp hZ C).symm
  ext B
  simp only [Set.mem_image, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  constructor
  · rintro ⟨M, hM, rfl⟩
    rcases isConj_iff.mp hM.symm with ⟨C, rfl⟩
    refine (isConj_iff.mpr ⟨C, ?_⟩).symm
    calc
      C * (Z * A) * C⁻¹ = (C * Z) * A * C⁻¹ := by simp only [mul_assoc]
      _ = (Z * C) * A * C⁻¹ := by rw [← (hcomm C).eq]
      _ = Z * (C * A * C⁻¹) := by simp only [mul_assoc]
  · intro hB
    rcases isConj_iff.mp hB.symm with ⟨C, rfl⟩
    refine ⟨C * A * C⁻¹, (isConj_iff.mpr ⟨C, rfl⟩).symm, ?_⟩
    calc
      Z * (C * A * C⁻¹) = (Z * C) * A * C⁻¹ := by simp only [mul_assoc]
      _ = (C * Z) * A * C⁻¹ := by rw [(hcomm C).eq]
      _ = C * (Z * A) * C⁻¹ := by simp only [mul_assoc]

/-- Left multiplication by `scalarTwo` maps the conjugacy class of `A` onto the conjugacy class
of `scalarTwo * A`. -/
theorem conjClass_scaleTwo_eq (A : SL(3, ZMod 7)) :
    (fun M ↦ scalarTwo * M) '' (ConjClasses.mk A).carrier =
      (ConjClasses.mk (scalarTwo * A)).carrier :=
  conjClass_center_mul_eq scalarTwo_mem_center A

/-- Left multiplication by `scalarFour` maps the conjugacy class of `A` onto the conjugacy
class of `scalarFour * A`. -/
theorem conjClass_scaleFour_eq (A : SL(3, ZMod 7)) :
    (fun M ↦ scalarFour * M) '' (ConjClasses.mk A).carrier =
      (ConjClasses.mk (scalarFour * A)).carrier :=
  conjClass_center_mul_eq scalarFour_mem_center A

/-- Scaling a conjugacy class by `scalarTwo` preserves its cardinality. -/
theorem ncard_conjClass_scaleTwo (A : SL(3, ZMod 7)) :
    (ConjClasses.mk (scalarTwo * A)).carrier.ncard = (ConjClasses.mk A).carrier.ncard := by
  rw [← conjClass_scaleTwo_eq]
  exact Set.InjOn.ncard_image (fun _ _ _ _ h ↦ mul_left_cancel h)

/-- Scaling a conjugacy class by `scalarFour` preserves its cardinality. -/
theorem ncard_conjClass_scaleFour (A : SL(3, ZMod 7)) :
    (ConjClasses.mk (scalarFour * A)).carrier.ncard = (ConjClasses.mk A).carrier.ncard := by
  rw [← conjClass_scaleFour_eq]
  exact Set.InjOn.ncard_image (fun _ _ _ _ h ↦ mul_left_cancel h)

/-- Conjugacy is preserved under taking `k`-th powers. -/
theorem isConj_pow {M N : SL(3, ZMod 7)} (h : IsConj M N) (k : ℕ) :
    IsConj (M ^ k) (N ^ k) :=
  h.pow k

/-- Orbit-stabilizer identity for conjugacy classes and centralizers in `SL(3, ZMod 7)`. -/
theorem ncard_conjClass_mul_natCard_centralizer (M : SL(3, ZMod 7)) :
    (ConjClasses.mk M).carrier.ncard *
      Nat.card (Subgroup.centralizer ({M} : Set SL(3, ZMod 7))) =
    Nat.card SL(3, ZMod 7) := by
  classical
  have horb : (ConjClasses.mk M).carrier.ncard =
      Fintype.card (MulAction.orbit (ConjAct SL(3, ZMod 7)) M) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ConjAct.orbit_eq_carrier_conjClasses]
  let S : Subgroup SL(3, ZMod 7) :=
    Subgroup.comap (ConjAct.toConjAct (G := SL(3, ZMod 7))).toMonoidHom
      (MulAction.stabilizer (ConjAct SL(3, ZMod 7)) M)
  have hS : Subgroup.centralizer ({M} : Set SL(3, ZMod 7)) = S :=
    Subgroup.centralizer_eq_comap_stabilizer M
  let e : S ≃ MulAction.stabilizer (ConjAct SL(3, ZMod 7)) M :=
    { toFun := fun g ↦ ⟨ConjAct.toConjAct (g : SL(3, ZMod 7)), g.2⟩
      invFun := fun g ↦ ⟨ConjAct.ofConjAct (g : ConjAct SL(3, ZMod 7)), g.2⟩
      left_inv := fun g ↦ Subtype.ext rfl
      right_inv := fun g ↦ Subtype.ext rfl }
  have hstab : Nat.card (Subgroup.centralizer ({M} : Set SL(3, ZMod 7))) =
      Fintype.card (MulAction.stabilizer (ConjAct SL(3, ZMod 7)) M) := by
    rw [hS, Nat.card_congr e, Nat.card_eq_fintype_card]
  have hgroup : Nat.card SL(3, ZMod 7) = Fintype.card (ConjAct SL(3, ZMod 7)) := by
    rw [Nat.card_eq_fintype_card, ConjAct.card]
  rw [horb, hstab, hgroup]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct SL(3, ZMod 7)) M

/-- The size of the conjugacy class of `M` equals `|SL(3, ZMod 7)| / |C(M)|`. -/
theorem ncard_conjClass_eq_div (M : SL(3, ZMod 7)) :
    (ConjClasses.mk M).carrier.ncard =
      Nat.card SL(3, ZMod 7) / Nat.card (Subgroup.centralizer ({M} : Set SL(3, ZMod 7))) :=
  Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' (ncard_conjClass_mul_natCard_centralizer M)

/-- Raising elements of a conjugacy class of order `n ≥ 2` to a coprime power `k` yields a
conjugacy class of the same cardinality. -/
theorem conjClass_pow_same_size (A : SL(3, ZMod 7)) {n k : ℕ} (hn : 2 ≤ n)
    (hord : orderOf A = n) (hk : Nat.Coprime k n) :
    ((fun M : SL(3, ZMod 7) ↦ M ^ k) '' (ConjClasses.mk A).carrier) =
      (ConjClasses.mk (A ^ k)).carrier ∧
    (ConjClasses.mk (A ^ k)).carrier.ncard = (ConjClasses.mk A).carrier.ncard := by
  have heq : ((fun M : SL(3, ZMod 7) ↦ M ^ k) '' (ConjClasses.mk A).carrier) =
      (ConjClasses.mk (A ^ k)).carrier := by
    ext B
    simp only [Set.mem_image, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact isConj_pow hM.symm k |>.symm
    · intro hB
      rcases isConj_iff.mp hB.symm with ⟨C, rfl⟩
      refine ⟨C * A * C⁻¹, ?_, ?_⟩
      · exact (isConj_iff.mpr ⟨C, rfl⟩).symm
      · exact conj_pow
  refine ⟨heq, ?_⟩
  rw [← heq]
  refine ncard_image_pow_of_coprime hn (ConjClasses.mk A).carrier (fun M hM ↦ ?_) hk
  have hconj : IsConj M A :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hM)
  exact (orderOf_eq_of_isConj hconj).trans hord

/-! ### Conjugacy class sizes of `matM1`, `matM2`, and `matM3` -/

/-- The conjugacy class of `matM1` in `SL(3, ZMod 7)` has size `2 ^ 5 * 3 ^ 2 * 7 ^ 3`. -/
theorem ncard_conjClass_matM1 :
    (ConjClasses.mk matM1).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  rw [ncard_conjClass_eq_div, natCard_SL3F7, natCard_centralizer_matM1]
  norm_num

/-- The conjugacy class of `matM2` in `SL(3, ZMod 7)` has size `2 ^ 5 * 3 ^ 2 * 7 ^ 3`. -/
theorem ncard_conjClass_matM2 :
    (ConjClasses.mk matM2).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  rw [ncard_conjClass_eq_div, natCard_SL3F7, natCard_centralizer_matM2]
  norm_num

/-- The conjugacy class of `matM3` in `SL(3, ZMod 7)` has size `2 ^ 5 * 3 ^ 2 * 7 ^ 3`. -/
theorem ncard_conjClass_matM3 :
    (ConjClasses.mk matM3).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  rw [ncard_conjClass_eq_div, natCard_SL3F7, natCard_centralizer_matM3]
  norm_num

end Papers.arxiv_2303_14393
