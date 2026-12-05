module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarmo Hietarinta, Paul Martin, Eric C.
   Rowell, "Solutions to the constant Yang-Baxter equation: additive charge conservation in
   three dimensions", arXiv:2310.03816, https://arxiv.org/abs/2310.03816, DOI:
   https://doi.org/10.1098/rspa.2023.0810. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03816.Basic
public import Papers.arxiv_2310_03816.Equations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Support Cases 1, 2, 3, and 4 (`§3.2`–`§3.4`)

Complete formalization of Sections 3.2–3.4 of Hietarinta–Martin–Rowell (*Solutions to the
constant Yang-Baxter equation: additive charge conservation in three dimensions*,
`arXiv:2310.03816`) over an arbitrary field `K`:

* **Case 1 (`§3.2`, `IsCase1`, `x₁ x₂ x₃ x₄ ≠ 0`)**: explicit parameter and matrix families
  `case1Params` / `case1Matrix` and `solCase1Params` / `solCase1Matrix`, the biquadratic relation
  `case1Poly`, equivalence `braidAnomaly_case1Matrix_eq_zero_iff`, determinant, invertibility,
  characteristic polynomial `(X - 1)^8 (X + (x₁ x₃ / b)^2)`, quadratic root formulas, Weierstrass
  elliptic curve parameterization (`case1_weierstrass_param`), and full classification
  `case1_complete_normalized` and `case1_complete`.
* **Cases 2 and 4 (`§3.3`, `x₁ x₃ ≠ 0` and `x₂ x₄ = 0`)**: nonexistence of invertible solutions
  (`no_sol_x1x3_ne_zero_x2x4_eq_zero`, `no_sol_case2`, `no_sol_case4`).
* **Case 3 (`§3.4`, `IsCase3`, `x₁ = x₂ = 0` and `x₃ x₄ ≠ 0`)**: explicit families
  `case311Params` / `case311Matrix` and `case312Params` / `case312Matrix`, determinants,
  invertibility, braid-equation verification, characteristic polynomials, nonexistence in branch
  3.2 (`no_sol_case32`), and full classification `case3_complete_normalized` and `case3_complete`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_03816

open Polynomial

section Preliminaries

variable {K : Type*}

private lemma ofMatrix_scaleMatrix [Semiring K] (c : K)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    AccParams.ofMatrix (scaleMatrix c M) = scaleParams c (AccParams.ofMatrix M) := by
  rw [scaleParams_def]; ext <;> simp

private lemma isCase1_scaleParams_iff [Field K] {c : K} (hc : c ≠ 0) (p : AccParams K) :
    IsCase1 (scaleParams c p) ↔ IsCase1 p := by
  simp [isCase1_iff, hc]

private lemma isCase3_scaleParams_iff [Field K] {c : K} (hc : c ≠ 0) (p : AccParams K) :
    IsCase3 (scaleParams c p) ↔ IsCase3 p := by
  simp [isCase3_iff, hc]

private lemma charpoly_fin_two [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ h01, Matrix.charmatrix_apply_ne _ _ _ h01.symm]
  simp only [map_add, map_sub, map_mul]; ring

private lemma charpoly_fin_three [CommRing K] (M : Matrix (Fin 3) (Fin 3) K) :
    M.charpoly =
      X ^ 3 - C (M 0 0 + M 1 1 + M 2 2) * X ^ 2 +
        C ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
          (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * X - C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ h01, Matrix.charmatrix_apply_ne _ _ _ h01.symm,
    Matrix.charmatrix_apply_ne _ _ _ h02, Matrix.charmatrix_apply_ne _ _ _ h02.symm,
    Matrix.charmatrix_apply_ne _ _ _ h12, Matrix.charmatrix_apply_ne _ _ _ h12.symm]
  simp only [map_add, map_sub, map_mul]; ring

private lemma eqs109_of_unit_outer [CommRing K] {p : AccParams K}
    (ha1 : p.a1 = 1) (ha12 : p.a12 = 1) (hb12 : p.b12 = 0) (hc12 : p.c12 = 0)
    (hd12 : p.d12 = 1) (ha23 : p.a23 = 1) (hb23 : p.b23 = 0) (hc23 : p.c23 = 0)
    (hd23 : p.d23 = 1) (ha3 : p.a3 = 1)
    (e18 : p.x1 * p.x3 + p.a13 * p.b13 * p.d13 = 0)
    (e23 : p.x2 * p.x4 + p.a13 * p.c13 * p.d13 = 0)
    (e50 : p.x3 * p.x4 - p.x2 * p.x1 + p.d13 * p.a13 * (p.d13 - p.a13) = 0)
    (e52 : p.x1 * p.x2 + p.a13 * (-1 + p.a13 + p.c13 * p.b13) = 0)
    (e58 : p.x1 * p.x3 * p.a2 + p.b13 * (p.d13 - 1 + p.a13) = 0)
    (e60 : p.x2 * p.x4 * p.a2 + p.c13 * (p.a13 - 1 + p.d13) = 0)
    (e66 : p.x3 * p.x4 + p.d13 * (-1 + p.d13 + p.c13 * p.b13) = 0)
    (e68 : p.x4 * (1 - p.d13 - p.a2) - p.x1 * p.c13 * p.d13 = 0)
    (e70 : p.x4 * p.a13 * p.b13 + p.x1 * (p.a2 + p.a13 - 1) = 0)
    (e74 : p.x2 * (1 - p.a13 - p.a2) - p.x3 * p.c13 * p.a13 = 0)
    (e76 : p.x2 * p.d13 * p.b13 + p.x3 * (-1 + p.d13 + p.a2) = 0)
    (e86 : p.x1 * p.x2 + p.x3 * p.x4 * p.a13 + (-p.a2 + p.a2 ^ 2) = 0)
    (e88 : p.x1 * p.x2 * p.d13 + p.x3 * p.x4 + (p.a2 ^ 2 - p.a2) = 0)
    (e90 : p.x1 * p.x2 * p.a2 + p.c13 * p.b13 - p.a13 + p.a13 ^ 2 = 0)
    (e92 : p.x3 * p.x4 * p.a2 + p.c13 * p.b13 + p.d13 ^ 2 - p.d13 = 0)
    (e94 : p.x1 * (p.a13 * p.d13 + p.a2 - p.d13) + p.x4 * p.b13 = 0)
    (e96 : p.x1 * p.c13 + p.x4 * (-p.a13 + p.a2 + p.a13 * p.d13) = 0)
    (e98 : p.x1 * (p.a13 + p.a2 ^ 2 - p.a2) + p.x4 * p.b13 = 0)
    (e100 : p.x1 * p.c13 + p.x4 * (-p.a2 + p.d13 + p.a2 ^ 2) = 0)
    (e102 : p.x2 * p.b13 + p.x3 * (p.a2 + p.d13 * p.a13 - p.a13) = 0)
    (e104 : p.x2 * (p.a2 - p.d13 + p.d13 * p.a13) + p.x3 * p.c13 = 0)
    (e106 : p.x2 * p.b13 + p.x3 * (p.a2 ^ 2 - p.a2 + p.d13) = 0)
    (e108 : p.x2 * (-p.a2 ^ 2 + p.a2 - p.a13) - p.x3 * p.c13 = 0) :
    Eqs109 p := by
  rw [eqs109_iff, eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff,
    eqsFiveTerm_iff]
  simp only [ha1, ha12, hb12, hc12, hd12, ha23, hb23, hc23, hd23, ha3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · (repeat' apply And.intro) <;> ring
  · refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by linear_combination e18, by linear_combination e18, by ring, by linear_combination e18,
      by linear_combination e18, by linear_combination e23, by linear_combination e23, by ring,
      by linear_combination e23, by linear_combination e23, by ring⟩
  · (repeat' apply And.intro) <;> ring
  · refine ⟨by ring, by linear_combination e50, by linear_combination e50,
      by linear_combination e52, by linear_combination e52, by ring, by ring, by ring, by ring,
      by linear_combination e58, by linear_combination e58, by linear_combination e60,
      by linear_combination e60, by ring, by ring, by ring, by ring, by linear_combination e66,
      by linear_combination e66, by linear_combination e68, by linear_combination -e68,
      by linear_combination e70, by linear_combination e70, by ring, by ring,
      by linear_combination e74, by linear_combination -e74, by linear_combination e76,
      by linear_combination e76, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring⟩
  · refine ⟨by linear_combination e86, by linear_combination e86, by linear_combination e88,
      by linear_combination e88, by linear_combination e90, by linear_combination e90,
      by linear_combination e92, by linear_combination e92, by linear_combination e94,
      by linear_combination e94, by linear_combination e96, by linear_combination e96,
      by linear_combination e98, by linear_combination e98, by linear_combination e100,
      by linear_combination e100, by linear_combination e102, by linear_combination e102,
      by linear_combination e104, by linear_combination e104, by linear_combination e106,
      by linear_combination e106, by linear_combination e108, by linear_combination -e108⟩

private lemma eqs109_of_case31_shape [CommRing K] {p : AccParams K}
    (ha1 : p.a1 = 1) (ha12 : p.a12 = 0) (ha13 : p.a13 = 0) (hx1 : p.x1 = 0) (hx2 : p.x2 = 0)
    (ha23 : p.a23 = 0)
    (e31 : p.d12 * (1 - p.d12 - p.c12 * p.b12) = 0)
    (e32 : p.d23 * (p.c23 * p.b23 - p.a3 ^ 2 + p.a3 * p.d23) = 0)
    (e41 : p.x3 * (p.b12 - p.c12 * p.b13 - p.d12 * p.b12) = 0)
    (e42 : p.x3 * (p.b13 - p.b12 ^ 2) = 0)
    (e43 : p.x3 * (p.c23 * p.b13 - p.a3 * p.b23 + p.d23 * p.b23) = 0)
    (e44 : p.x3 * (p.a3 * p.b13 - p.b23 ^ 2) = 0)
    (e45 : p.x4 * (p.c12 - p.c12 * p.d12 - p.c13 * p.b12) = 0)
    (e46 : p.x4 * (p.c13 - p.c12 ^ 2) = 0)
    (e47 : p.x4 * (p.c13 * p.a3 - p.c23 ^ 2) = 0)
    (e48 : p.x4 * (p.c13 * p.b23 - p.c23 * p.a3 + p.c23 * p.d23) = 0)
    (e62 : p.x3 * p.x4 * p.b12 + p.b23 * (p.d12 * p.d13 - p.d12 * p.d23) = 0)
    (e63 : p.x3 * p.x4 * p.b23 + p.b12 * (-p.d12 * p.d23 + p.d13 * p.d23) = 0)
    (e64 : p.x3 * p.x4 * p.c12 + p.c23 * (p.d12 * p.d13 - p.d12 * p.d23) = 0)
    (e65 : p.x3 * p.x4 * p.c23 + p.c12 * (-p.d12 * p.d23 + p.d13 * p.d23) = 0)
    (e66 : p.x3 * p.x4 * p.d12 + p.d13 * (-1 + p.d13 + p.c13 * p.b13) = 0)
    (e67 : p.x3 * p.x4 * p.d23 + p.d13 * (p.c13 * p.b13 - p.a3 ^ 2 + p.a3 * p.d13) = 0)
    (e68 : p.x4 * (p.d12 - p.d13 - p.a2 * p.d12) = 0)
    (e69 : p.x4 * (p.a2 * p.d23 + p.a3 * p.d13 - p.a3 * p.d23) = 0)
    (e76 : p.x3 * (-p.d12 + p.d13 + p.a2 * p.d12) = 0)
    (e77 : p.x3 * (p.a2 * p.d23 + p.a3 * p.d13 - p.a3 * p.d23) = 0)
    (e82 : p.x3 * (p.a2 * p.b12 - p.a2 * p.b23 + p.d12 * p.b23 - p.d23 * p.b12) = 0)
    (e83 : p.x4 * (p.c12 * p.a2 - p.c12 * p.d23 - p.a2 * p.c23 + p.c23 * p.d12) = 0)
    (e84 : p.c12 * p.d13 * p.b12 - p.c23 * p.d13 * p.b23 + p.d12 ^ 2 * p.d23 -
      p.d12 * p.d23 ^ 2 = 0)
    (e88 : p.x3 * p.x4 * p.a3 + p.d23 * (-p.b23 * p.c23 + p.a2 ^ 2 - p.a2 * p.d23) = 0)
    (e89 : p.x3 * p.x4 + p.d12 * (-p.b12 * p.c12 + p.a2 ^ 2 - p.a2 * p.d12) = 0)
    (e92 : p.x3 * p.x4 * p.a2 - p.c12 * p.d23 * p.b12 + p.c13 * p.d23 * p.b13 = 0)
    (e93 : p.x3 * p.x4 * p.a2 + p.c13 * p.d12 * p.b13 - p.c23 * p.d12 * p.b23 = 0)
    (e94 : p.x4 * (-p.b12 ^ 2 + p.b13) = 0)
    (e95 : p.x4 * (p.b13 * p.a3 - p.b23 ^ 2) = 0)
    (e100 : p.x4 * (-p.b23 * p.c12 + p.a2 ^ 2) = 0)
    (e101 : p.x4 * (-p.b12 * p.c23 + p.a2 ^ 2) = 0)
    (e104 : p.x3 * (p.c13 - p.c12 ^ 2) = 0)
    (e105 : p.x3 * (p.c13 * p.a3 - p.c23 ^ 2) = 0)
    (e106 : p.x3 * (p.a2 ^ 2 - p.c23 * p.b12) = 0)
    (e107 : p.x3 * (-p.c12 * p.b23 + p.a2 ^ 2) = 0) :
    Eqs109 p := by
  rw [eqs109_iff, eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff,
    eqsFiveTerm_iff]
  simp only [ha1, ha12, ha13, hx1, hx2, ha23]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · (repeat' apply And.intro) <;> ring
  · (repeat' apply And.intro) <;> ring
  · refine ⟨by ring, by ring, by linear_combination e31, by linear_combination e32,
      by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by linear_combination e41, by linear_combination e42, by linear_combination e43,
      by linear_combination e44, by linear_combination e45, by linear_combination e46,
      by linear_combination e47, by linear_combination e48⟩
  · refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by linear_combination e62, by linear_combination e63,
      by linear_combination e64, by linear_combination e65, by linear_combination e66,
      by linear_combination e67, by linear_combination e68, by linear_combination e69,
      by ring, by ring, by ring, by ring, by ring, by ring, by linear_combination e76,
      by linear_combination e77, by ring, by ring, by ring, by ring, by linear_combination e82,
      by linear_combination e83, by linear_combination e84, by ring⟩
  · refine ⟨by ring, by ring, by linear_combination e88, by linear_combination e89,
      by ring, by ring, by linear_combination e92, by linear_combination e93,
      by linear_combination e94, by linear_combination e95, by ring, by ring, by ring, by ring,
      by linear_combination e100, by linear_combination e101, by ring, by ring,
      by linear_combination e104, by linear_combination e105, by linear_combination e106,
      by linear_combination e107, by ring, by ring⟩

end Preliminaries

/-! ### Section 3.2: Support Case 1 (`x₁ x₂ x₃ x₄ ≠ 0`) -/

section Case1

variable {K : Type*}

/-- The biquadratic polynomial `b² a (a - 1) + b x₁ x₃ (a - 1) + a x₁² x₃²` governing the
Case 1 solution family. -/
def case1Poly [Ring K] (a b x₁ x₃ : K) : K :=
  b ^ 2 * a * (a - 1) + b * x₁ * x₃ * (a - 1) + a * x₁ ^ 2 * x₃ ^ 2

/-- Definitional expansion of `case1Poly`. -/
theorem case1Poly_def [Ring K] (a b x₁ x₃ : K) :
    case1Poly a b x₁ x₃ =
      b ^ 2 * a * (a - 1) + b * x₁ * x₃ * (a - 1) + a * x₁ ^ 2 * x₃ ^ 2 := by rfl

/-- The 19-parameter ACC ansatz for the Case 1 family (`x₁ x₂ x₃ x₄ ≠ 0`) in terms of
`(a, b, x₁, x₃)` with `a = a₁₃` and `b = b₁₃`. -/
def case1Params [Field K] (a b x₁ x₃ : K) : AccParams K where
  a1 := 1
  a12 := 1
  b12 := 0
  c12 := 0
  d12 := 1
  a13 := a
  x1 := x₁
  b13 := b
  x2 := x₃ * (a - 1) / b
  a2 := (x₁ * x₃ + b) / b
  x3 := x₃
  c13 := x₁ ^ 2 * x₃ ^ 2 / b ^ 3
  x4 := -x₁ * (a * b + x₁ * x₃) / (a * b ^ 2)
  d13 := -x₁ * x₃ / (a * b)
  a23 := 1
  b23 := 0
  c23 := 0
  d23 := 1
  a3 := 1

/-- Definitional expansion of `case1Params`. -/
theorem case1Params_def [Field K] (a b x₁ x₃ : K) :
    case1Params a b x₁ x₃ =
      ⟨1, 1, 0, 0, 1, a, x₁, b, x₃ * (a - 1) / b, (x₁ * x₃ + b) / b, x₃,
        x₁ ^ 2 * x₃ ^ 2 / b ^ 3, -x₁ * (a * b + x₁ * x₃) / (a * b ^ 2), -x₁ * x₃ / (a * b),
        1, 0, 0, 1, 1⟩ := by rfl

section Case1Simp
variable [Field K] (a b x₁ x₃ : K)
@[simp] theorem case1Params_a1 : (case1Params a b x₁ x₃).a1 = 1 := by rfl
@[simp] theorem case1Params_a12 : (case1Params a b x₁ x₃).a12 = 1 := by rfl
@[simp] theorem case1Params_b12 : (case1Params a b x₁ x₃).b12 = 0 := by rfl
@[simp] theorem case1Params_c12 : (case1Params a b x₁ x₃).c12 = 0 := by rfl
@[simp] theorem case1Params_d12 : (case1Params a b x₁ x₃).d12 = 1 := by rfl
@[simp] theorem case1Params_a13 : (case1Params a b x₁ x₃).a13 = a := by rfl
@[simp] theorem case1Params_x1 : (case1Params a b x₁ x₃).x1 = x₁ := by rfl
@[simp] theorem case1Params_b13 : (case1Params a b x₁ x₃).b13 = b := by rfl
@[simp] theorem case1Params_x2 : (case1Params a b x₁ x₃).x2 = x₃ * (a - 1) / b := by rfl
@[simp] theorem case1Params_a2 : (case1Params a b x₁ x₃).a2 = (x₁ * x₃ + b) / b := by rfl
@[simp] theorem case1Params_x3 : (case1Params a b x₁ x₃).x3 = x₃ := by rfl
@[simp] theorem case1Params_c13 : (case1Params a b x₁ x₃).c13 = x₁ ^ 2 * x₃ ^ 2 / b ^ 3 := by rfl
@[simp] theorem case1Params_x4 :
    (case1Params a b x₁ x₃).x4 = -x₁ * (a * b + x₁ * x₃) / (a * b ^ 2) := by rfl
@[simp] theorem case1Params_d13 : (case1Params a b x₁ x₃).d13 = -x₁ * x₃ / (a * b) := by rfl
@[simp] theorem case1Params_a23 : (case1Params a b x₁ x₃).a23 = 1 := by rfl
@[simp] theorem case1Params_b23 : (case1Params a b x₁ x₃).b23 = 0 := by rfl
@[simp] theorem case1Params_c23 : (case1Params a b x₁ x₃).c23 = 0 := by rfl
@[simp] theorem case1Params_d23 : (case1Params a b x₁ x₃).d23 = 1 := by rfl
@[simp] theorem case1Params_a3 : (case1Params a b x₁ x₃).a3 = 1 := by rfl
end Case1Simp

/-- The `9 × 9` matrix on `Fin 3 × Fin 3` associated to `case1Params a b x₁ x₃`. -/
def case1Matrix [Field K] (a b x₁ x₃ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case1Params a b x₁ x₃).toMatrix

/-- Definitional expansion of `case1Matrix`. -/
theorem case1Matrix_def [Field K] (a b x₁ x₃ : K) :
    case1Matrix a b x₁ x₃ = (case1Params a b x₁ x₃).toMatrix := by rfl

/-- `case1Matrix a b x₁ x₃` satisfies additive charge conservation. -/
theorem isACC_case1Matrix [Field K] (a b x₁ x₃ : K) : IsACC (case1Matrix a b x₁ x₃) :=
  isACC_toMatrix _

/-- Under `a ≠ 0`, `a ≠ 1`, `b ≠ 0`, `x₁ ≠ 0`, `x₃ ≠ 0`, and `case1Poly a b x₁ x₃ = 0`, the
parameters `case1Params a b x₁ x₃` belong to `IsCase1`. -/
theorem isCase1_case1Params [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (ha1 : a ≠ 1) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) :
    IsCase1 (case1Params a b x₁ x₃) := by
  rw [isCase1_iff]
  rw [case1Poly_def] at hpoly
  have hab : a * b + x₁ * x₃ ≠ 0 := by
    intro hsum
    have h0 : a ^ 3 * b ^ 2 = 0 := by
      linear_combination hpoly + (-b * (a - 1) + a * (a * b - x₁ * x₃)) * hsum
    exact mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hb) h0
  refine ⟨hx₁, ?_, hx₃, ?_⟩
  · simp only [case1Params_x2]
    exact div_ne_zero (mul_ne_zero hx₃ (sub_ne_zero.mpr ha1)) hb
  · simp only [case1Params_x4]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx₁) hab) (mul_ne_zero ha (pow_ne_zero 2 hb))

/-- Equivalence between the braid Yang–Baxter equation for `case1Matrix a b x₁ x₃` and the
biquadratic constraint `case1Poly a b x₁ x₃ = 0` when `a ≠ 0` and `b ≠ 0`. -/
theorem braidAnomaly_case1Matrix_eq_zero_iff [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    braidAnomaly (case1Matrix a b x₁ x₃) = 0 ↔ case1Poly a b x₁ x₃ = 0 := by
  rw [case1Matrix_def, braidAnomaly_eq_zero_iff_eqs109]
  constructor
  · intro h
    have h52 := h.a52
    simp only [case1Params_x1, case1Params_x2, case1Params_a12, case1Params_a13, case1Params_a1,
      case1Params_c13, case1Params_b13] at h52
    rw [case1Poly_def]
    field_simp [hb] at h52
    linear_combination h52
  · intro hpoly
    rw [case1Poly_def] at hpoly
    refine eqs109_of_unit_outer rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [case1Params_a13, case1Params_x1, case1Params_b13, case1Params_x2, case1Params_a2,
      case1Params_x3, case1Params_c13, case1Params_x4, case1Params_d13]
    · field_simp [ha, hb]; ring
    · field_simp [ha, hb]; linear_combination -x₁ * x₃ * hpoly
    · field_simp [ha, hb]; ring
    · field_simp [ha, hb]; linear_combination hpoly
    · field_simp [ha, hb]; linear_combination hpoly
    · field_simp [ha, hb]; linear_combination -x₁ * x₃ * hpoly
    · field_simp [ha, hb]; linear_combination -x₁ * x₃ * hpoly
    · field_simp [ha, hb]; linear_combination x₁ ^ 2 * x₃ * hpoly
    · field_simp [ha, hb]; ring
    · field_simp [ha, hb]; linear_combination -x₃ * hpoly
    · field_simp [ha, hb]; ring
    · field_simp [ha, hb]; ring
    · field_simp [ha, hb]; ring
    · field_simp [ha, hb]; linear_combination hpoly
    · field_simp [ha, hb]; linear_combination -x₁ * x₃ * hpoly
    · field_simp [ha, hb]; ring
    · field_simp [ha, hb]; linear_combination x₁ * hpoly
    · field_simp [ha, hb]; linear_combination x₁ * hpoly
    · field_simp [ha, hb]; linear_combination -x₁ ^ 2 * x₃ * hpoly
    · field_simp [ha, hb]; ring
    · field_simp [ha, hb]; linear_combination x₃ * hpoly
    · field_simp [ha, hb]; linear_combination x₃ * hpoly
    · field_simp [ha, hb]; linear_combination -x₃ * hpoly

private lemma det_block13_case1Params [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (x₁ x₃ : K) :
    (block13 (case1Params a b x₁ x₃)).det = -((x₁ * x₃ / b) ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [block13_00, block13_01, block13_02, block13_10, block13_11, block13_12,
    block13_20, block13_21, block13_22, case1Params_a13, case1Params_x1, case1Params_b13,
    case1Params_x2, case1Params_a2, case1Params_x3, case1Params_c13, case1Params_x4,
    case1Params_d13]
  field_simp [ha, hb]; ring

/-- Exact determinant of `case1Matrix a b x₁ x₃` when `a ≠ 0` and `b ≠ 0`. -/
theorem det_case1Matrix [Field K] {a b x₁ x₃ : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (case1Matrix a b x₁ x₃).det = -((x₁ * x₃ / b) ^ 2) := by
  rw [case1Matrix_def, det_accMatrix, det_block12, det_block23,
    det_block13_case1Params ha hb x₁ x₃]
  simp only [case1Params_a1, case1Params_a12, case1Params_b12, case1Params_c12, case1Params_d12,
    case1Params_a23, case1Params_b23, case1Params_c23, case1Params_d23, case1Params_a3]
  ring

/-- `case1Matrix a b x₁ x₃` is invertible whenever `a, b, x₁, x₃` are nonzero. -/
theorem isUnit_case1Matrix [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    IsUnit (case1Matrix a b x₁ x₃) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_case1Matrix ha hb]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero (mul_ne_zero hx₁ hx₃) hb))

/-- Characteristic polynomial `(X - 1)^8 (X + (x₁ x₃ / b)^2)` of `case1Matrix a b x₁ x₃` on the
Yang–Baxter locus `case1Poly a b x₁ x₃ = 0`. -/
theorem charpoly_case1Matrix [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    (case1Matrix a b x₁ x₃).charpoly =
      (X - 1) ^ 8 * (X + C ((x₁ * x₃ / b) ^ 2)) := by
  rw [case1Matrix_def, charpoly_accMatrix, charpoly_fin_two, charpoly_fin_two, charpoly_fin_three,
    det_block13_case1Params ha hb x₁ x₃]
  simp only [block12_00, block12_01, block12_10, block12_11, block23_00, block23_01, block23_10,
    block23_11, block13_00, block13_01, block13_02, block13_10, block13_11, block13_12,
    block13_20, block13_21, block13_22, case1Params_a1, case1Params_a12, case1Params_b12,
    case1Params_c12, case1Params_d12, case1Params_a13, case1Params_x1, case1Params_b13,
    case1Params_x2, case1Params_a2, case1Params_x3, case1Params_c13, case1Params_x4,
    case1Params_d13, case1Params_a23, case1Params_b23, case1Params_c23, case1Params_d23,
    case1Params_a3]
  rw [case1Poly_def] at hpoly
  have htr : a + (x₁ * x₃ + b) / b + -x₁ * x₃ / (a * b) = 1 + 1 - (x₁ * x₃ / b) ^ 2 := by
    apply eq_of_sub_eq_zero; field_simp [ha, hb]; linear_combination hpoly
  have hm2 : (a * ((x₁ * x₃ + b) / b) - x₁ * (x₃ * (a - 1) / b)) +
      (a * (-x₁ * x₃ / (a * b)) - b * (x₁ ^ 2 * x₃ ^ 2 / b ^ 3)) +
      ((x₁ * x₃ + b) / b * (-x₁ * x₃ / (a * b)) -
        x₃ * (-x₁ * (a * b + x₁ * x₃) / (a * b ^ 2))) =
      1 - ((x₁ * x₃ / b) ^ 2 + (x₁ * x₃ / b) ^ 2) := by
    apply eq_of_sub_eq_zero; field_simp [ha, hb]; linear_combination hpoly
  rw [htr, hm2]
  generalize (x₁ * x₃ / b) ^ 2 = q
  simp only [map_one, map_add, map_sub, map_neg, mul_one, mul_zero, sub_zero]
  ring

/-- Reparameterized Case 1 polynomial `β² a (a - 1) + β (a - 1) + a` under `b = x₁ x₃ β`. -/
def solCase1Poly [Ring K] (a β : K) : K :=
  β ^ 2 * a * (a - 1) + β * (a - 1) + a

/-- Definitional expansion of `solCase1Poly`. -/
theorem solCase1Poly_def [Ring K] (a β : K) :
    solCase1Poly a β = β ^ 2 * a * (a - 1) + β * (a - 1) + a := by rfl

/-- Reparameterized Case 1 `AccParams` with `b = x₁ * x₃ * β`. -/
def solCase1Params [Field K] (a β x₁ x₃ : K) : AccParams K :=
  case1Params a (x₁ * x₃ * β) x₁ x₃

/-- Definitional expansion of `solCase1Params`. -/
theorem solCase1Params_def [Field K] (a β x₁ x₃ : K) :
    solCase1Params a β x₁ x₃ = case1Params a (x₁ * x₃ * β) x₁ x₃ := by rfl

/-- Reparameterized Case 1 `9 × 9` matrix with `b = x₁ * x₃ * β`. -/
def solCase1Matrix [Field K] (a β x₁ x₃ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (solCase1Params a β x₁ x₃).toMatrix

/-- Definitional expansion of `solCase1Matrix`. -/
theorem solCase1Matrix_def [Field K] (a β x₁ x₃ : K) :
    solCase1Matrix a β x₁ x₃ = (solCase1Params a β x₁ x₃).toMatrix := by rfl

/-- Factorization `case1Poly a (x₁ x₃ β) x₁ x₃ = x₁² x₃² solCase1Poly a β`. -/
theorem case1Poly_mul_beta [CommRing K] (a β x₁ x₃ : K) :
    case1Poly a (x₁ * x₃ * β) x₁ x₃ = x₁ ^ 2 * x₃ ^ 2 * solCase1Poly a β := by
  rw [case1Poly_def, solCase1Poly_def]; ring

/-- Simplified block-13 entry formulas for `solCase1Params a β x₁ x₃` when `a, β, x₁, x₃ ≠ 0`. -/
theorem solCase1Params_entries [Field K] {a β x₁ x₃ : K}
    (ha : a ≠ 0) (hβ : β ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    (solCase1Params a β x₁ x₃).x2 = (a - 1) / (β * x₁) ∧
      (solCase1Params a β x₁ x₃).a2 = (β + 1) / β ∧
      (solCase1Params a β x₁ x₃).c13 = 1 / (β ^ 3 * x₁ * x₃) ∧
      (solCase1Params a β x₁ x₃).x4 = -(a * β + 1) / (a * β ^ 2 * x₃) ∧
      (solCase1Params a β x₁ x₃).d13 = -1 / (a * β) := by
  rw [solCase1Params_def]
  simp only [case1Params_x2, case1Params_a2, case1Params_c13, case1Params_x4, case1Params_d13]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals field_simp [ha, hβ, hx₁, hx₃]
  ring

/-- Braid equation equivalence for the normalized Case 1 family `solCase1Matrix a β x₁ x₃`. -/
theorem braidAnomaly_solCase1Matrix_eq_zero_iff [Field K] {a β x₁ x₃ : K}
    (ha : a ≠ 0) (hβ : β ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    braidAnomaly (solCase1Matrix a β x₁ x₃) = 0 ↔
      β ^ 2 * a * (a - 1) + β * (a - 1) + a = 0 := by
  have hb : x₁ * x₃ * β ≠ 0 := mul_ne_zero (mul_ne_zero hx₁ hx₃) hβ
  rw [solCase1Matrix_def, solCase1Params_def, ← case1Matrix_def,
    braidAnomaly_case1Matrix_eq_zero_iff ha hb, case1Poly_mul_beta, solCase1Poly_def,
    mul_eq_zero]
  have hx : x₁ ^ 2 * x₃ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx₁) (pow_ne_zero 2 hx₃)
  exact ⟨fun h ↦ h.resolve_left hx, Or.inr⟩

/-- Quadratic root characterization of `case1Poly a b x₁ x₃ = 0` in terms of `x₁ * x₃ / b` over
any field of characteristic `≠ 2` admitting a square root `r` of `(a - 1)² - 4 a² (a - 1)`. -/
theorem case1Poly_eq_zero_iff_quadratic [Field K] {a b x₁ x₃ r : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : r ^ 2 = (a - 1) ^ 2 - 4 * a ^ 2 * (a - 1)) :
    case1Poly a b x₁ x₃ = 0 ↔
      x₁ * x₃ / b = (-(a - 1) + r) / (2 * a) ∨ x₁ * x₃ / b = (-(a - 1) - r) / (2 * a) := by
  obtain ⟨u, hbu⟩ : ∃ u : K, x₁ * x₃ = b * u := ⟨x₁ * x₃ / b, (mul_div_cancel₀ _ hb).symm⟩
  have hu_eq : x₁ * x₃ / b = u := by rw [hbu, mul_div_cancel_left₀ _ hb]
  rw [hu_eq]
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have h4 : (4 : K) ≠ 0 := by
    have : (2 : K) * 2 ≠ 0 := mul_ne_zero h2 h2
    norm_num at this ⊢; exact this
  have key : 4 * a * case1Poly a b x₁ x₃ =
      b ^ 2 * ((2 * a * u + (a - 1) - r) * (2 * a * u + (a - 1) + r)) := by
    rw [case1Poly_def]
    linear_combination b ^ 2 * hr + 4 * a * (b * (a - 1) + a * (x₁ * x₃ + b * u)) * hbu
  constructor
  · intro hp
    have h0 : b ^ 2 * ((2 * a * u + (a - 1) - r) * (2 * a * u + (a - 1) + r)) = 0 := by
      rw [← key, hp, mul_zero]
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hb)) with hL | hR
    · left; rw [eq_div_iff h2a]; linear_combination hL
    · right; rw [eq_div_iff h2a]; linear_combination hR
  · intro hor
    have hprod : (2 * a * u + (a - 1) - r) * (2 * a * u + (a - 1) + r) = 0 := by
      rcases hor with hL | hR
      · rw [eq_div_iff h2a] at hL
        have : 2 * a * u + (a - 1) - r = 0 := by linear_combination hL
        rw [this, zero_mul]
      · rw [eq_div_iff h2a] at hR
        have : 2 * a * u + (a - 1) + r = 0 := by linear_combination hR
        rw [this, mul_zero]
    exact (mul_eq_zero.mp (key.trans (by rw [hprod, mul_zero]))).resolve_left (mul_ne_zero h4 ha)

/-- Reciprocal quadratic root characterization of `case1Poly a b x₁ x₃ = 0` in terms of
`b / (x₁ * x₃)` when `s² = 1 / a² - 4 / (a - 1)`. -/
theorem case1Poly_eq_zero_iff_inv_quadratic [Field K] {a b x₁ x₃ s : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (ha1 : a ≠ 1) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hs : s ^ 2 = 1 / a ^ 2 - 4 / (a - 1)) :
    case1Poly a b x₁ x₃ = 0 ↔
      b / (x₁ * x₃) = (-1 / a + s) / 2 ∨ b / (x₁ * x₃) = (-1 / a - s) / 2 := by
  have hxy : x₁ * x₃ ≠ 0 := mul_ne_zero hx₁ hx₃
  obtain ⟨β, hbβ⟩ : ∃ β : K, b = x₁ * x₃ * β :=
    ⟨b / (x₁ * x₃), (mul_div_cancel₀ _ hxy).symm⟩
  have hβ_eq : b / (x₁ * x₃) = β := by rw [hbβ, mul_div_cancel_left₀ _ hxy]
  rw [hβ_eq]
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have key : 4 * case1Poly a b x₁ x₃ / (x₁ ^ 2 * x₃ ^ 2 * a * (a - 1)) =
      (2 * β + 1 / a - s) * (2 * β + 1 / a + s) := by
    rw [hbβ, case1Poly_mul_beta, solCase1Poly_def]
    apply eq_of_sub_eq_zero
    have hs' : a ^ 2 * (a - 1) * s ^ 2 = (a - 1) - 4 * a ^ 2 := by
      have h := congrArg (fun z ↦ a ^ 2 * (a - 1) * z) hs
      field_simp [ha, ha1'] at h
      linear_combination h
    field_simp [ha, ha1', hx₁, hx₃]
    linear_combination hs'
  have hden : x₁ ^ 2 * x₃ ^ 2 * a * (a - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx₁) (pow_ne_zero 2 hx₃)) ha) ha1'
  have h4 : (4 : K) ≠ 0 := by
    have : (2 : K) * 2 ≠ 0 := mul_ne_zero h2 h2
    norm_num at this ⊢; exact this
  constructor
  · intro hp
    have h0 : (2 * β + 1 / a - s) * (2 * β + 1 / a + s) = 0 := by
      rw [← key, hp, mul_zero, zero_div]
    rcases mul_eq_zero.mp h0 with hL | hR
    · left; rw [eq_div_iff h2]; linear_combination hL
    · right; rw [eq_div_iff h2]; linear_combination hR
  · intro hor
    have hprod : (2 * β + 1 / a - s) * (2 * β + 1 / a + s) = 0 := by
      rcases hor with hL | hR
      · rw [eq_div_iff h2] at hL
        have : 2 * β + 1 / a - s = 0 := by linear_combination hL
        rw [this, zero_mul]
      · rw [eq_div_iff h2] at hR
        have : 2 * β + 1 / a + s = 0 := by linear_combination hR
        rw [this, mul_zero]
    have hdiv : 4 * case1Poly a b x₁ x₃ / (x₁ ^ 2 * x₃ ^ 2 * a * (a - 1)) = 0 :=
      key.trans hprod
    rw [div_eq_zero_iff] at hdiv
    exact (mul_eq_zero.mp (hdiv.resolve_right hden)).resolve_left h4

private lemma case1_params_classification [Field K] {p : AccParams K}
    (hU : IsUnit p.toMatrix) (hEq : Eqs109 p) (hC : IsCase1 p) (ha1 : p.a1 = 1) :
    p.a13 ≠ 0 ∧ p.a13 ≠ 1 ∧ p.b13 ≠ 0 ∧ p.x1 ≠ 0 ∧ p.x3 ≠ 0 ∧
      case1Poly p.a13 p.b13 p.x1 p.x3 = 0 ∧
      p = case1Params p.a13 p.b13 p.x1 p.x3 := by
  rcases (isCase1_iff p).mp hC with ⟨hx1, hx2, hx3, hx4⟩
  rcases (isUnit_accMatrix_iff p).mp hU with ⟨_, hdet12, hdet13, hdet23, ha3_ne⟩
  have hx13 : p.x1 * p.x3 ≠ 0 := mul_ne_zero hx1 hx3
  have hx24 : p.x2 * p.x4 ≠ 0 := mul_ne_zero hx2 hx4
  have hb12 : p.b12 = 0 := (mul_eq_zero.mp hEq.a7).resolve_left hx13
  have hb23 : p.b23 = 0 := (mul_eq_zero.mp hEq.a8).resolve_left hx13
  have hc12 : p.c12 = 0 := (mul_eq_zero.mp hEq.a5).resolve_left hx24
  have hc23 : p.c23 = 0 := (mul_eq_zero.mp hEq.a6).resolve_left hx24
  rw [det_block12, hb12, zero_mul, sub_zero] at hdet12
  rw [det_block23, hb23, zero_mul, sub_zero] at hdet23
  have ha12_ne : p.a12 ≠ 0 := left_ne_zero_of_mul hdet12
  have ha12 : p.a12 = 1 := by
    have h := hEq.a29; rw [ha1, hb12, mul_zero, sub_zero] at h
    exact sub_eq_zero.mp (by linear_combination -((mul_eq_zero.mp h).resolve_left ha12_ne))
  have hd12 : p.d12 = 1 := by
    have h := (mul_eq_zero.mp hEq.a12).resolve_left hx13
    linear_combination -h + ha12
  have hd23 : p.d23 = 1 := by
    have h := (mul_eq_zero.mp hEq.a11).resolve_left (mul_ne_zero hx1 hx2)
    linear_combination -h + hd12
  have ha23 : p.a23 = 1 := by
    have h := (mul_eq_zero.mp hEq.a13).resolve_left hx13
    linear_combination h + hd23
  have ha3 : p.a3 = 1 := by
    have h := hEq.a30; rw [ha23, hb23, mul_zero, zero_sub] at h
    have h' : -p.a3 * (p.a3 - 1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr ha3_ne))
  have habd : p.a13 * p.b13 * p.d13 = -(p.x1 * p.x3) := by
    have h := hEq.a18; rw [hd23] at h; linear_combination h
  have habd_ne : p.a13 * p.b13 * p.d13 ≠ 0 := by rw [habd]; exact neg_ne_zero.mpr hx13
  have ha13_ne : p.a13 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul habd_ne)
  have hb13_ne : p.b13 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul habd_ne)
  have hd13 : p.d13 = -p.x1 * p.x3 / (p.a13 * p.b13) := by
    rw [eq_div_iff (mul_ne_zero ha13_ne hb13_ne)]; linear_combination habd
  have ha13_ne_one : p.a13 ≠ 1 := by
    intro ha13_one
    have hbd : p.b13 * p.d13 = -(p.x1 * p.x3) := by rw [ha13_one, one_mul] at habd; exact habd
    have ha2_one : p.a2 = 1 := by
      have h58 := hEq.a58; rw [ha12, hd23, ha13_one] at h58
      have h' : p.x1 * p.x3 * (p.a2 - 1) = 0 := by linear_combination h58 - hbd
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hx13)
    have h86 := hEq.a86; rw [ha1, ha13_one, ha12, ha2_one, hb12] at h86
    have h88 := hEq.a88; rw [ha3, hd23, hb23, ha2_one] at h88
    have hd13_one : p.d13 = 1 := by
      have hdiff : p.x1 * p.x2 * (p.d13 - 1) = 0 := by linear_combination h88 - h86
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hx1 hx2))
    have hb_eq : p.b13 = -(p.x1 * p.x3) := by rw [hd13_one, mul_one] at hbd; exact hbd
    have hx34_one : p.x3 * p.x4 = 1 := by
      have h70 := hEq.a70; rw [ha13_one, ha2_one, ha23, ha3, hb_eq] at h70
      have h' : p.x1 * (1 - p.x3 * p.x4) = 0 := by linear_combination h70
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hx1)).symm
    have hx12_one : p.x1 * p.x2 = 1 := by
      have h102 := hEq.a102; rw [ha1, hb12, ha2_one, ha12, hd13_one, ha13_one, hb_eq] at h102
      have h' : p.x3 * (1 - p.x1 * p.x2) = 0 := by linear_combination h102
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hx3)).symm
    have htwo : (2 : K) = 0 := by linear_combination h86 - hx12_one - hx34_one
    have hc13_eq : p.c13 = -(p.x2 * p.x4) := by
      have h23 := hEq.a23; rw [hd12, ha13_one, hd13_one] at h23; linear_combination h23
    apply hdet13
    rw [Matrix.det_fin_three]
    simp only [block13_00, block13_01, block13_02, block13_10, block13_11, block13_12,
      block13_20, block13_21, block13_22, ha13_one, ha2_one, hd13_one, hb_eq, hc13_eq]
    linear_combination -(1 + 3 * p.x1 * p.x2) * hx34_one - 4 * hx12_one - 2 * htwo
  have ha13_sub : p.a13 - 1 ≠ 0 := sub_ne_zero.mpr ha13_ne_one
  have ha2_rel : p.b13 * (p.a2 - 1) = p.x1 * p.x3 := by
    have h70 := hEq.a70; rw [ha23, ha3] at h70
    have h94 := hEq.a94; rw [hd12, hb12, ha1] at h94
    have hcomb : p.x1 * (p.a13 - 1) * (p.b13 * (p.a2 - 1) - p.x1 * p.x3) = 0 := by
      linear_combination p.b13 * p.a13 * h94 - p.b13 * h70 - p.x1 * (p.a13 - 1) * habd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero hx1 ha13_sub))
  have ha2 : p.a2 = (p.x1 * p.x3 + p.b13) / p.b13 := by
    rw [eq_div_iff hb13_ne]; linear_combination ha2_rel
  have hx2_eq : p.x2 = p.x3 * (p.a13 - 1) / p.b13 := by
    have h102 := hEq.a102; rw [ha1, hb12, ha12] at h102
    have h' : p.x2 * p.b13 ^ 2 - p.x3 * (p.a13 - 1) * p.b13 = 0 := by
      linear_combination p.b13 * h102 + p.x3 * (-ha2_rel - habd)
    rw [eq_div_iff hb13_ne]
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp (show (p.x2 * p.b13 - p.x3 * (p.a13 - 1)) * p.b13 = 0 by
        linear_combination h')).resolve_right hb13_ne)
  have hx4_eq : p.x4 = -p.x1 * (p.a13 * p.b13 + p.x1 * p.x3) / (p.a13 * p.b13 ^ 2) := by
    have h70 := hEq.a70; rw [ha23, ha3] at h70
    rw [eq_div_iff (mul_ne_zero ha13_ne (pow_ne_zero 2 hb13_ne))]
    linear_combination p.b13 * h70 - p.x1 * ha2_rel
  have hc13_1 : p.a13 * p.b13 ^ 2 * p.c13 =
      -(p.a13 - 1) * (p.a13 * p.b13 + p.x1 * p.x3) := by
    have h23 := hEq.a23; rw [hd12] at h23
    have hx2' : p.x2 * p.b13 = p.x3 * (p.a13 - 1) := by
      rw [hx2_eq, div_mul_cancel₀ _ hb13_ne]
    have hx4' : p.x4 * p.a13 * p.b13 ^ 2 = -p.x1 * (p.a13 * p.b13 + p.x1 * p.x3) := by
      rw [hx4_eq, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero ha13_ne (pow_ne_zero 2 hb13_ne))]
    have h' : p.x1 * p.x3 * (p.a13 * p.b13 ^ 2 * p.c13 +
        (p.a13 - 1) * (p.a13 * p.b13 + p.x1 * p.x3)) = 0 := by
      linear_combination -p.a13 * p.b13 ^ 3 * h23 + p.c13 * p.a13 * p.b13 ^ 2 * habd +
        p.x4 * p.a13 * p.b13 ^ 2 * hx2' + p.x3 * (p.a13 - 1) * hx4'
    linear_combination (mul_eq_zero.mp h').resolve_left hx13
  have hc13_2 : p.b13 ^ 3 * p.c13 =
      -(p.a13 - 1) * (p.a13 * p.b13 ^ 2 + p.x1 * p.x3 * (p.x1 * p.x3 + p.b13)) := by
    have h108 := hEq.a108; rw [hb23, hd23, ha12] at h108
    have hx2' : p.x2 * p.b13 = p.x3 * (p.a13 - 1) := by
      rw [hx2_eq, div_mul_cancel₀ _ hb13_ne]
    have ha2' : p.a2 * p.b13 = p.x1 * p.x3 + p.b13 := by
      rw [ha2, div_mul_cancel₀ _ hb13_ne]
    have h' : p.x3 * (p.b13 ^ 3 * p.c13 +
        (p.a13 - 1) * (p.a13 * p.b13 ^ 2 + p.x1 * p.x3 * (p.x1 * p.x3 + p.b13))) = 0 := by
      linear_combination -p.b13 ^ 3 * h108 +
        (-p.a2 ^ 2 * p.b13 ^ 2 + p.a2 * p.b13 ^ 2 - p.a13 * p.b13 ^ 2) * hx2' -
        p.x3 * (p.a13 - 1) * (p.a2 * p.b13 + p.x1 * p.x3) * ha2'
    linear_combination (mul_eq_zero.mp h').resolve_left hx3
  have hpoly : case1Poly p.a13 p.b13 p.x1 p.x3 = 0 := by
    rw [case1Poly_def]
    have h' : -(p.a13 - 1) *
        (p.b13 ^ 2 * p.a13 * (p.a13 - 1) + p.b13 * p.x1 * p.x3 * (p.a13 - 1) +
          p.a13 * p.x1 ^ 2 * p.x3 ^ 2) = 0 := by
      linear_combination p.b13 * hc13_1 - p.a13 * hc13_2
    exact (mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr ha13_sub)
  have hc13_eq : p.c13 = p.x1 ^ 2 * p.x3 ^ 2 / p.b13 ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hb13_ne)]
    have hpoly' := hpoly; rw [case1Poly_def] at hpoly'
    have h' : p.a13 * (p.c13 * p.b13 ^ 3 - p.x1 ^ 2 * p.x3 ^ 2) = 0 := by
      linear_combination p.b13 * hc13_1 - hpoly'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left ha13_ne)
  refine ⟨ha13_ne, ha13_ne_one, hb13_ne, hx1, hx3, hpoly, ?_⟩
  ext <;> simp [ha1, ha12, hb12, hc12, hd12, hx2_eq, ha2, hc13_eq, hx4_eq, hd13,
    ha23, hb23, hc23, hd23, ha3]

/-- Normalized Case 1 classification (`a₁ = 1`): every invertible ACC braid solution in `IsCase1`
with `(AccParams.ofMatrix M).a1 = 1` is of the form `case1Matrix a b x₁ x₃` with `a ≠ 0, 1`,
`b, x₁, x₃ ≠ 0`, and `case1Poly a b x₁ x₃ = 0`. -/
theorem case1_complete_normalized [Field K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hYB : braidAnomaly M = 0)
    (hC : IsCase1 (AccParams.ofMatrix M)) (ha1 : (AccParams.ofMatrix M).a1 = 1) :
    let p := AccParams.ofMatrix M
    p.a13 ≠ 0 ∧ p.a13 ≠ 1 ∧ p.b13 ≠ 0 ∧ p.x1 ≠ 0 ∧ p.x3 ≠ 0 ∧
      case1Poly p.a13 p.b13 p.x1 p.x3 = 0 ∧
      M = case1Matrix p.a13 p.b13 p.x1 p.x3 := by
  set p := AccParams.ofMatrix M
  have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
  rw [← hpM] at hU hYB
  have hEq : Eqs109 p := (braidAnomaly_eq_zero_iff_eqs109 p).mp hYB
  rcases case1_params_classification hU hEq hC ha1 with
    ⟨ha0, ha1', hb0, hx1, hx3, hpoly, hp_eq⟩
  refine ⟨ha0, ha1', hb0, hx1, hx3, hpoly, ?_⟩
  rw [← hpM, case1Matrix_def, ← hp_eq]

/-- Complete classification of Support Case 1 (`x₁ x₂ x₃ x₄ ≠ 0`) up to overall nonzero scalar
rescaling over an arbitrary field `K`. -/
theorem case1_complete [Field K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hYB : braidAnomaly M = 0)
    (hC : IsCase1 (AccParams.ofMatrix M)) :
    ∃ (c : Kˣ) (a b x₁ x₃ : K),
      a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ x₁ ≠ 0 ∧ x₃ ≠ 0 ∧
        case1Poly a b x₁ x₃ = 0 ∧
        scaleMatrix (c : K) M = case1Matrix a b x₁ x₃ := by
  set p := AccParams.ofMatrix M
  have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
  have ha1_ne : p.a1 ≠ 0 := ((isUnit_accMatrix_iff p).mp (hpM.symm ▸ hU)).1
  let c : Kˣ := Units.mk0 p.a1⁻¹ (inv_ne_zero ha1_ne)
  set M' := scaleMatrix (c : K) M
  have hACC' : IsACC M' := isACC_scaleMatrix (c : K) hACC
  have hU' : IsUnit M' := (isUnit_scaleMatrix c).mpr hU
  have hYB' : braidAnomaly M' = 0 := by rw [braidAnomaly_scaleMatrix, hYB, smul_zero]
  have hC' : IsCase1 (AccParams.ofMatrix M') := by
    rw [ofMatrix_scaleMatrix, isCase1_scaleParams_iff c.ne_zero]; exact hC
  have ha1' : (AccParams.ofMatrix M').a1 = 1 := by
    rw [ofMatrix_scaleMatrix, scaleParams_def]; exact inv_mul_cancel₀ ha1_ne
  rcases case1_complete_normalized hACC' hU' hYB' hC' ha1' with
    ⟨ha0, ha1_ne1, hb0, hx1, hx3, hpoly, hM'⟩
  exact ⟨c, _, _, _, _, ha0, ha1_ne1, hb0, hx1, hx3, hpoly, hM'⟩

/-- Weierstrass elliptic curve parameterization (`§3.2`) of the Case 1 biquadratic locus over any
field `K` of characteristic `≠ 2, 3`: for `(wp, dwp)` satisfying
`dwp ^ 2 = 4 * wp ^ 3 - wp / 12 + 161 / 216` (where `161 / 216 = 7 * 23 / (2³ * 3³)`) away from
`12 * wp = 5` and `12 * wp = -7`, the coordinates `a = -wp + 5 / 12` and
`b = 6 * x₁ * x₃ * (12 * wp + 7 + 12 * dwp) / ((12 * wp - 5) * (12 * wp + 7))` give an invertible
`IsCase1` Yang–Baxter solution `case1Matrix a b x₁ x₃`. -/
theorem case1_weierstrass_param [Field K] {wp dwp x₁ x₃ : K}
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hwp5 : 12 * wp - 5 ≠ 0) (hwp7 : 12 * wp + 7 ≠ 0)
    (hcurve : dwp ^ 2 = 4 * wp ^ 3 - wp / 12 + 161 / 216) :
    let a := -wp + 5 / 12
    let b := 6 * x₁ * x₃ * (12 * wp + 7 + 12 * dwp) / ((12 * wp - 5) * (12 * wp + 7))
    a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ case1Poly a b x₁ x₃ = 0 ∧
      IsUnit (case1Matrix a b x₁ x₃) ∧ IsCase1 (case1Params a b x₁ x₃) ∧
      braidAnomaly (case1Matrix a b x₁ x₃) = 0 := by
  intro a b
  have h6 : (6 : K) ≠ 0 := by
    have : (2 : K) * 3 ≠ 0 := mul_ne_zero h2 h3
    norm_num at this ⊢; exact this
  have h12 : (12 : K) ≠ 0 := by
    have : (2 : K) * 6 ≠ 0 := mul_ne_zero h2 h6
    norm_num at this ⊢; exact this
  have h216 : (216 : K) ≠ 0 := by
    have : (6 : K) ^ 3 ≠ 0 := pow_ne_zero 3 h6
    norm_num at this ⊢; exact this
  have h12_wp : (12 : K) * (wp / 12) = wp := mul_div_cancel₀ wp h12
  have h12_5 : (12 : K) * (5 / 12 : K) = 5 := mul_div_cancel₀ 5 h12
  have h216_161 : (216 : K) * (161 / 216 : K) = 161 := mul_div_cancel₀ 161 h216
  have hcurve' : 216 * dwp ^ 2 = 864 * wp ^ 3 - 18 * wp + 161 := by
    linear_combination 216 * hcurve - 18 * h12_wp + h216_161
  have ha12_eq : 12 * a = -(12 * wp - 5) := by dsimp [a]; linear_combination h12_5
  have ha1_12_eq : 12 * (a - 1) = -(12 * wp + 7) := by dsimp [a]; linear_combination h12_5
  have ha0 : a ≠ 0 := fun h ↦ hwp5 (neg_eq_zero.mp (by rw [← ha12_eq, h, mul_zero]))
  have ha1 : a ≠ 1 := fun h ↦ hwp7 (neg_eq_zero.mp (by rw [← ha1_12_eq, h, sub_self, mul_zero]))
  have hnum : 12 * wp + 7 + 12 * dwp ≠ 0 := by
    have hprod : 3 * (12 * wp + 7 + 12 * dwp) * (12 * wp + 7 - 12 * dwp) =
        -(12 * wp - 5) ^ 2 * (12 * wp + 7) := by linear_combination -2 * hcurve'
    intro h0
    have hRHS : -(12 * wp - 5) ^ 2 * (12 * wp + 7) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hwp5)) hwp7
    exact hRHS (by rw [← hprod, h0, mul_zero, zero_mul])
  set D := (12 * wp - 5) * (12 * wp + 7)
  have hD : D ≠ 0 := mul_ne_zero hwp5 hwp7
  have hb0 : b ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h6 hx₁) hx₃) hnum) hD
  have hbD : b * D = 6 * x₁ * x₃ * (12 * wp + 7 + 12 * dwp) := div_mul_cancel₀ _ hD
  have hpoly : case1Poly a b x₁ x₃ = 0 := by
    have h144D : (12 : K) ^ 2 * D ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 h12) (pow_ne_zero 2 hD)
    have hmul : (12 : K) ^ 2 * D ^ 2 * case1Poly a b x₁ x₃ = 0 := by
      have hrew : (12 : K) ^ 2 * D ^ 2 * case1Poly a b x₁ x₃ =
          (b * D) ^ 2 * (12 * a) * (12 * (a - 1)) +
            12 * (b * D) * D * x₁ * x₃ * (12 * (a - 1)) +
            12 * (12 * a) * D ^ 2 * x₁ ^ 2 * x₃ ^ 2 := by
        rw [case1Poly_def]; ring
      rw [hrew, ha12_eq, ha1_12_eq, hbD]
      dsimp [D]
      linear_combination 24 * ((12 * wp - 5) * (12 * wp + 7)) * x₁ ^ 2 * x₃ ^ 2 * hcurve'
    exact (mul_eq_zero.mp hmul).resolve_left h144D
  exact ⟨ha0, ha1, hb0, hpoly, isUnit_case1Matrix ha0 hb0 hx₁ hx₃,
    isCase1_case1Params ha0 ha1 hb0 hx₁ hx₃ hpoly,
    (braidAnomaly_case1Matrix_eq_zero_iff ha0 hb0).mpr hpoly⟩

end Case1

/-! ### Section 3.3: Support Cases 2 and 4 (`x₁ x₃ ≠ 0` and `x₂ x₄ = 0`) -/

section Cases2And4

variable {K : Type*}

private lemma no_sol_x1x3_x2x4_params [Field K] {p : AccParams K}
    (hU : IsUnit p.toMatrix) (hEq : Eqs109 p)
    (hx13 : p.x1 * p.x3 ≠ 0) (hx24 : p.x2 * p.x4 = 0) (ha1 : p.a1 = 1) : False := by
  have hx1 : p.x1 ≠ 0 := left_ne_zero_of_mul hx13
  have hx3 : p.x3 ≠ 0 := right_ne_zero_of_mul hx13
  rcases (isUnit_accMatrix_iff p).mp hU with ⟨_, hdet12, _, hdet23, ha3_ne⟩
  have hb12 : p.b12 = 0 := (mul_eq_zero.mp hEq.a7).resolve_left hx13
  have hb23 : p.b23 = 0 := (mul_eq_zero.mp hEq.a8).resolve_left hx13
  rw [det_block12, hb12, zero_mul, sub_zero] at hdet12
  rw [det_block23, hb23, zero_mul, sub_zero] at hdet23
  have ha12_ne : p.a12 ≠ 0 := left_ne_zero_of_mul hdet12
  have hd12_ne : p.d12 ≠ 0 := right_ne_zero_of_mul hdet12
  have ha23_ne : p.a23 ≠ 0 := left_ne_zero_of_mul hdet23
  have hd23_ne : p.d23 ≠ 0 := right_ne_zero_of_mul hdet23
  have ha12 : p.a12 = 1 := by
    have h := hEq.a29; rw [ha1, hb12, mul_zero, sub_zero] at h
    exact sub_eq_zero.mp (by linear_combination -((mul_eq_zero.mp h).resolve_left ha12_ne))
  have hd12 : p.d12 = 1 := by
    have h := hEq.a31; rw [ha1, hb12, mul_zero, sub_zero] at h
    exact sub_eq_zero.mp (by linear_combination -((mul_eq_zero.mp h).resolve_left hd12_ne))
  have hd23 : p.d23 = 1 := by
    have h : p.x1 * p.x3 * (p.d23 - p.a12) = 0 := by linear_combination hEq.a18 - hEq.a19
    linear_combination (mul_eq_zero.mp h).resolve_left hx13 + ha12
  have ha23 : p.a23 = 1 := by
    have h := (mul_eq_zero.mp hEq.a13).resolve_left hx13; linear_combination h + hd23
  have ha3 : p.a3 = 1 := by
    have h := hEq.a30; rw [ha23, hb23, mul_zero, zero_sub] at h
    have h' : -p.a3 * (p.a3 - 1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr ha3_ne))
  have habd_ne : p.a13 * p.b13 * p.d13 ≠ 0 := by
    have h := hEq.a19; rw [ha12, mul_one] at h
    have habd : p.a13 * p.b13 * p.d13 = -(p.x1 * p.x3) := by linear_combination h
    rw [habd]; exact neg_ne_zero.mpr hx13
  have ha13_ne : p.a13 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul habd_ne)
  have hd13_ne : p.d13 ≠ 0 := right_ne_zero_of_mul habd_ne
  have hc13 : p.c13 = 0 := by
    have h := hEq.a24; rw [hx24, zero_mul, zero_add] at h
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hd13_ne)).resolve_left ha13_ne)
  rcases mul_eq_zero.mp hx24 with hx2 | hx4
  · have hd13_eq : p.d13 = 1 - p.a2 := by
      have h := hEq.a76
      simp only [hx2, ha1, hd12, zero_mul, zero_add, one_mul, mul_one] at h
      linear_combination (mul_eq_zero.mp h).resolve_left hx3
    have h106 := hEq.a106
    simp only [hx2, ha23, hb12, hd13_eq, zero_mul, mul_zero, zero_add, mul_one] at h106
    have hsq : p.x3 * (1 - p.a2) ^ 2 = 0 := by linear_combination h106
    have ha2_eq : 1 - p.a2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hx3)
    exact hd13_ne (hd13_eq.trans ha2_eq)
  · have ha13_eq : p.a13 = 1 - p.a2 := by
      have h := hEq.a70
      simp only [hx4, ha23, ha3, zero_mul, zero_add, one_mul, mul_one] at h
      linear_combination (mul_eq_zero.mp h).resolve_left hx1
    have h98 := hEq.a98
    simp only [hx4, hd12, hb23, ha13_eq, zero_mul, add_zero, mul_one] at h98
    have hsq : p.x1 * (1 - p.a2) ^ 2 = 0 := by linear_combination h98
    have ha2_eq : 1 - p.a2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hx1)
    exact ha13_ne (ha13_eq.trans ha2_eq)

/-- Nonexistence of invertible ACC Yang–Baxter solutions whenever `x₁ * x₃ ≠ 0` and
`x₂ * x₄ = 0`. -/
theorem no_sol_x1x3_ne_zero_x2x4_eq_zero [Field K]
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M)
    (hx13 : (AccParams.ofMatrix M).x1 * (AccParams.ofMatrix M).x3 ≠ 0)
    (hx24 : (AccParams.ofMatrix M).x2 * (AccParams.ofMatrix M).x4 = 0) :
    braidAnomaly M ≠ 0 := by
  intro hYB
  set p := AccParams.ofMatrix M
  have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
  have ha1_ne : p.a1 ≠ 0 := ((isUnit_accMatrix_iff p).mp (hpM.symm ▸ hU)).1
  let c : Kˣ := Units.mk0 p.a1⁻¹ (inv_ne_zero ha1_ne)
  set p' := scaleParams (c : K) p
  have hU' : IsUnit p'.toMatrix := by
    rw [toMatrix_scaleParams, hpM]; exact (isUnit_scaleMatrix c).mpr hU
  have hYB' : braidAnomaly p'.toMatrix = 0 := by
    rw [toMatrix_scaleParams, hpM, braidAnomaly_scaleMatrix, hYB, smul_zero]
  have hEq' : Eqs109 p' := (braidAnomaly_eq_zero_iff_eqs109 p').mp hYB'
  have hx13' : p'.x1 * p'.x3 ≠ 0 := by
    simp only [p', scaleParams_x1, scaleParams_x3]
    exact mul_ne_zero (mul_ne_zero c.ne_zero (left_ne_zero_of_mul hx13))
      (mul_ne_zero c.ne_zero (right_ne_zero_of_mul hx13))
  have hx24' : p'.x2 * p'.x4 = 0 := by
    simp only [p', scaleParams_x2, scaleParams_x4]
    linear_combination (c : K) ^ 2 * hx24
  have ha1' : p'.a1 = 1 := by dsimp [p']; rw [scaleParams_def]; exact inv_mul_cancel₀ ha1_ne
  exact no_sol_x1x3_x2x4_params hU' hEq' hx13' hx24' ha1'

/-- Support Case 2 (`x₁, x₂, x₃ ≠ 0` and `x₄ = 0`) admits no invertible ACC braid solutions. -/
theorem no_sol_case2 [Field K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hC : IsCase2 (AccParams.ofMatrix M)) :
    braidAnomaly M ≠ 0 := by
  rcases (isCase2_iff _).mp hC with ⟨hx1, _, hx3, hx4⟩
  exact no_sol_x1x3_ne_zero_x2x4_eq_zero hACC hU (mul_ne_zero hx1 hx3) (by rw [hx4, mul_zero])

/-- Support Case 4 (`x₁, x₃ ≠ 0` and `x₂ = x₄ = 0`) admits no invertible ACC braid solutions. -/
theorem no_sol_case4 [Field K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hC : IsCase4 (AccParams.ofMatrix M)) :
    braidAnomaly M ≠ 0 := by
  rcases (isCase4_iff _).mp hC with ⟨hx1, hx2, hx3, _⟩
  exact no_sol_x1x3_ne_zero_x2x4_eq_zero hACC hU (mul_ne_zero hx1 hx3) (by rw [hx2, zero_mul])

end Cases2And4

/-! ### Section 3.4: Support Case 3 (`x₁ = x₂ = 0` and `x₃ x₄ ≠ 0`) -/

section Case3

variable {K : Type*}

/-- First Support Case 3 solution family `case311Params a c x₄` (`b₁₂ c₁₂ = a²`). -/
def case311Params [Field K] (a c x₄ : K) : AccParams K where
  a1 := 1
  a12 := 0
  b12 := a ^ 2 / c
  c12 := c
  d12 := 1 - a ^ 2
  a13 := 0
  x1 := 0
  b13 := a ^ 4 / c ^ 2
  x2 := 0
  a2 := a
  x3 := a * (a ^ 2 - 1) ^ 2 / x₄
  c13 := c ^ 2
  x4 := x₄
  d13 := (a + 1) * (a - 1) ^ 2
  a23 := 0
  b23 := a ^ 2 / c
  c23 := c
  d23 := 1 - a ^ 2
  a3 := 1

/-- Definitional expansion of `case311Params`. -/
theorem case311Params_def [Field K] (a c x₄ : K) :
    case311Params a c x₄ =
      ⟨1, 0, a ^ 2 / c, c, 1 - a ^ 2, 0, 0, a ^ 4 / c ^ 2, 0, a,
        a * (a ^ 2 - 1) ^ 2 / x₄, c ^ 2, x₄, (a + 1) * (a - 1) ^ 2,
        0, a ^ 2 / c, c, 1 - a ^ 2, 1⟩ := by rfl

section Case311Simp
variable [Field K] (a c x₄ : K)
@[simp] theorem case311Params_a1 : (case311Params a c x₄).a1 = 1 := by rfl
@[simp] theorem case311Params_a12 : (case311Params a c x₄).a12 = 0 := by rfl
@[simp] theorem case311Params_b12 : (case311Params a c x₄).b12 = a ^ 2 / c := by rfl
@[simp] theorem case311Params_c12 : (case311Params a c x₄).c12 = c := by rfl
@[simp] theorem case311Params_d12 : (case311Params a c x₄).d12 = 1 - a ^ 2 := by rfl
@[simp] theorem case311Params_a13 : (case311Params a c x₄).a13 = 0 := by rfl
@[simp] theorem case311Params_x1 : (case311Params a c x₄).x1 = 0 := by rfl
@[simp] theorem case311Params_b13 : (case311Params a c x₄).b13 = a ^ 4 / c ^ 2 := by rfl
@[simp] theorem case311Params_x2 : (case311Params a c x₄).x2 = 0 := by rfl
@[simp] theorem case311Params_a2 : (case311Params a c x₄).a2 = a := by rfl
@[simp] theorem case311Params_x3 : (case311Params a c x₄).x3 = a * (a ^ 2 - 1) ^ 2 / x₄ := by rfl
@[simp] theorem case311Params_c13 : (case311Params a c x₄).c13 = c ^ 2 := by rfl
@[simp] theorem case311Params_x4 : (case311Params a c x₄).x4 = x₄ := by rfl
@[simp] theorem case311Params_d13 : (case311Params a c x₄).d13 = (a + 1) * (a - 1) ^ 2 := by rfl
@[simp] theorem case311Params_a23 : (case311Params a c x₄).a23 = 0 := by rfl
@[simp] theorem case311Params_b23 : (case311Params a c x₄).b23 = a ^ 2 / c := by rfl
@[simp] theorem case311Params_c23 : (case311Params a c x₄).c23 = c := by rfl
@[simp] theorem case311Params_d23 : (case311Params a c x₄).d23 = 1 - a ^ 2 := by rfl
@[simp] theorem case311Params_a3 : (case311Params a c x₄).a3 = 1 := by rfl
end Case311Simp

/-- The `9 × 9` matrix on `Fin 3 × Fin 3` associated to `case311Params a c x₄`. -/
def case311Matrix [Field K] (a c x₄ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case311Params a c x₄).toMatrix

/-- Definitional expansion of `case311Matrix`. -/
theorem case311Matrix_def [Field K] (a c x₄ : K) :
    case311Matrix a c x₄ = (case311Params a c x₄).toMatrix := by rfl

/-- `case311Matrix a c x₄` satisfies additive charge conservation. -/
theorem isACC_case311Matrix [Field K] (a c x₄ : K) : IsACC (case311Matrix a c x₄) :=
  isACC_toMatrix _

/-- `case311Params a c x₄` belongs to `IsCase3` when `a ≠ 0, 1, -1` and `x₄ ≠ 0`. -/
theorem isCase3_case311Params [Field K] {a c x₄ : K}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha_neg1 : a ≠ -1) (hx₄ : x₄ ≠ 0) :
    IsCase3 (case311Params a c x₄) := by
  rw [isCase3_iff]
  have ha2_ne : a ^ 2 - 1 ≠ 0 := by
    have hfac : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr ha1) (fun h ↦ ha_neg1 (eq_neg_of_add_eq_zero_left h))
  exact ⟨rfl, rfl, div_ne_zero (mul_ne_zero ha0 (pow_ne_zero 2 ha2_ne)) hx₄, hx₄⟩

private lemma det_block13_case311Params [Field K] {c : K} (hc : c ≠ 0) (a x₄ : K) :
    (block13 (case311Params a c x₄)).det = -(a ^ 5) := by
  rw [Matrix.det_fin_three]
  simp only [block13_00, block13_01, block13_02, block13_10, block13_11, block13_12,
    block13_20, block13_21, block13_22, case311Params_a13, case311Params_x1, case311Params_b13,
    case311Params_x2, case311Params_a2, case311Params_x3, case311Params_c13, case311Params_x4,
    case311Params_d13]
  field_simp [hc]; ring

/-- Exact determinant `-(a ^ 9)` of `case311Matrix a c x₄` when `c ≠ 0`. -/
theorem det_case311Matrix [Field K] {a c x₄ : K} (hc : c ≠ 0) :
    (case311Matrix a c x₄).det = -(a ^ 9) := by
  rw [case311Matrix_def, det_accMatrix, det_block12, det_block23,
    det_block13_case311Params hc a x₄]
  simp only [case311Params_a1, case311Params_a12, case311Params_b12, case311Params_c12,
    case311Params_d12, case311Params_a23, case311Params_b23, case311Params_c23,
    case311Params_d23, case311Params_a3]
  field_simp [hc]; ring

/-- `case311Matrix a c x₄` is invertible whenever `a ≠ 0` and `c ≠ 0`. -/
theorem isUnit_case311Matrix [Field K] {a c x₄ : K} (ha : a ≠ 0) (hc : c ≠ 0) :
    IsUnit (case311Matrix a c x₄) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_case311Matrix hc]
  exact neg_ne_zero.mpr (pow_ne_zero 9 ha)

/-- `case311Matrix a c x₄` satisfies the braid Yang–Baxter equation whenever `c ≠ 0` and
`x₄ ≠ 0`. -/
theorem braidAnomaly_case311Matrix_eq_zero [Field K] {a c x₄ : K}
    (hc : c ≠ 0) (hx₄ : x₄ ≠ 0) :
    braidAnomaly (case311Matrix a c x₄) = 0 := by
  rw [case311Matrix_def, braidAnomaly_eq_zero_iff_eqs109]
  refine eqs109_of_case31_shape rfl rfl rfl rfl rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ <;>
  · simp only [case311Params_b12, case311Params_c12, case311Params_d12, case311Params_b13,
      case311Params_a2, case311Params_x3, case311Params_c13, case311Params_x4, case311Params_d13,
      case311Params_b23, case311Params_c23, case311Params_d23, case311Params_a3]
    field_simp [hc, hx₄]; ring

/-- Characteristic polynomial `(X - 1)^5 (X + a²)^3 (X - a³)` of `case311Matrix a c x₄` when
`c ≠ 0` and `x₄ ≠ 0`. -/
theorem charpoly_case311Matrix [Field K] {a c x₄ : K} (hc : c ≠ 0) (hx₄ : x₄ ≠ 0) :
    (case311Matrix a c x₄).charpoly =
      (X - 1) ^ 5 * (X + C (a ^ 2)) ^ 3 * (X - C (a ^ 3)) := by
  rw [case311Matrix_def, charpoly_accMatrix, charpoly_fin_two, charpoly_fin_two,
    charpoly_fin_three, det_block13_case311Params hc a x₄]
  simp only [block12_00, block12_01, block12_10, block12_11, block23_00, block23_01, block23_10,
    block23_11, block13_00, block13_01, block13_02, block13_10, block13_11, block13_12,
    block13_20, block13_21, block13_22, case311Params_a1, case311Params_a12, case311Params_b12,
    case311Params_c12, case311Params_d12, case311Params_a13, case311Params_x1, case311Params_b13,
    case311Params_x2, case311Params_a2, case311Params_x3, case311Params_c13, case311Params_x4,
    case311Params_d13, case311Params_a23, case311Params_b23, case311Params_c23, case311Params_d23,
    case311Params_a3]
  have hm12 : (0 : K) * (1 - a ^ 2) - a ^ 2 / c * c = -(a ^ 2) := by field_simp [hc]; ring
  have hm13 : ((0 : K) * a - 0 * 0) + (0 * ((a + 1) * (a - 1) ^ 2) - a ^ 4 / c ^ 2 * c ^ 2) +
      (a * ((a + 1) * (a - 1) ^ 2) - a * (a ^ 2 - 1) ^ 2 / x₄ * x₄) =
      -a ^ 2 + a ^ 3 - a ^ 5 := by field_simp [hc, hx₄]; ring
  rw [hm12, hm13]
  simp only [map_one, map_add, map_sub, map_mul, map_neg, map_pow, zero_add]; ring

/-- Any root of `ω² + ω + 1 = 0` satisfies `ω³ = 1`. -/
theorem omega_cubed_eq_one [CommRing K] {ω : K} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Over a field of characteristic `≠ 3`, `ω² + ω + 1 = 0` is equivalent to `ω³ = 1 ∧ ω ≠ 1`. -/
theorem omega_sq_add_omega_add_one_eq_zero_iff [Field K] {ω : K} (h3 : (3 : K) ≠ 0) :
    ω ^ 2 + ω + 1 = 0 ↔ ω ^ 3 = 1 ∧ ω ≠ 1 := by
  constructor
  · intro hω
    refine ⟨omega_cubed_eq_one hω, ?_⟩
    rintro rfl; apply h3; linear_combination hω
  · rintro ⟨hω3, hω1⟩
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)

/-- Second Support Case 3 solution family `case312Params ω a c x₄`, parameterized by a root `ω`
of `ω² + ω + 1 = 0` and nonzero scalars `a, c, x₄`. -/
def case312Params [Field K] (ω a c x₄ : K) : AccParams K where
  a1 := 1
  a12 := 0
  b12 := ω * a / c
  c12 := c
  d12 := 1 - ω * a
  a13 := 0
  x1 := 0
  b13 := ω ^ 2 * a ^ 2 / c ^ 2
  x2 := 0
  a2 := a
  x3 := (ω ^ 2 - a) * (a - 1) * a / x₄
  c13 := c ^ 2
  x4 := x₄
  d13 := (1 - ω * a) * (1 - a)
  a23 := 0
  b23 := a ^ 2 / c
  c23 := ω ^ 2 * a * c
  d23 := ω * a * (a - 1)
  a3 := ω * a ^ 2

/-- Definitional expansion of `case312Params`. -/
theorem case312Params_def [Field K] (ω a c x₄ : K) :
    case312Params ω a c x₄ =
      ⟨1, 0, ω * a / c, c, 1 - ω * a, 0, 0, ω ^ 2 * a ^ 2 / c ^ 2, 0, a,
        (ω ^ 2 - a) * (a - 1) * a / x₄, c ^ 2, x₄, (1 - ω * a) * (1 - a),
        0, a ^ 2 / c, ω ^ 2 * a * c, ω * a * (a - 1), ω * a ^ 2⟩ := by rfl

section Case312Simp
variable [Field K] (ω a c x₄ : K)
@[simp] theorem case312Params_a1 : (case312Params ω a c x₄).a1 = 1 := by rfl
@[simp] theorem case312Params_a12 : (case312Params ω a c x₄).a12 = 0 := by rfl
@[simp] theorem case312Params_b12 : (case312Params ω a c x₄).b12 = ω * a / c := by rfl
@[simp] theorem case312Params_c12 : (case312Params ω a c x₄).c12 = c := by rfl
@[simp] theorem case312Params_d12 : (case312Params ω a c x₄).d12 = 1 - ω * a := by rfl
@[simp] theorem case312Params_a13 : (case312Params ω a c x₄).a13 = 0 := by rfl
@[simp] theorem case312Params_x1 : (case312Params ω a c x₄).x1 = 0 := by rfl
@[simp] theorem case312Params_b13 : (case312Params ω a c x₄).b13 = ω ^ 2 * a ^ 2 / c ^ 2 := by rfl
@[simp] theorem case312Params_x2 : (case312Params ω a c x₄).x2 = 0 := by rfl
@[simp] theorem case312Params_a2 : (case312Params ω a c x₄).a2 = a := by rfl
@[simp] theorem case312Params_x3 :
    (case312Params ω a c x₄).x3 = (ω ^ 2 - a) * (a - 1) * a / x₄ := by rfl
@[simp] theorem case312Params_c13 : (case312Params ω a c x₄).c13 = c ^ 2 := by rfl
@[simp] theorem case312Params_x4 : (case312Params ω a c x₄).x4 = x₄ := by rfl
@[simp] theorem case312Params_d13 :
    (case312Params ω a c x₄).d13 = (1 - ω * a) * (1 - a) := by rfl
@[simp] theorem case312Params_a23 : (case312Params ω a c x₄).a23 = 0 := by rfl
@[simp] theorem case312Params_b23 : (case312Params ω a c x₄).b23 = a ^ 2 / c := by rfl
@[simp] theorem case312Params_c23 : (case312Params ω a c x₄).c23 = ω ^ 2 * a * c := by rfl
@[simp] theorem case312Params_d23 : (case312Params ω a c x₄).d23 = ω * a * (a - 1) := by rfl
@[simp] theorem case312Params_a3 : (case312Params ω a c x₄).a3 = ω * a ^ 2 := by rfl
end Case312Simp

/-- The `9 × 9` matrix on `Fin 3 × Fin 3` associated to `case312Params ω a c x₄`. -/
def case312Matrix [Field K] (ω a c x₄ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case312Params ω a c x₄).toMatrix

/-- Definitional expansion of `case312Matrix`. -/
theorem case312Matrix_def [Field K] (ω a c x₄ : K) :
    case312Matrix ω a c x₄ = (case312Params ω a c x₄).toMatrix := by rfl

/-- `case312Matrix ω a c x₄` satisfies additive charge conservation. -/
theorem isACC_case312Matrix [Field K] (ω a c x₄ : K) : IsACC (case312Matrix ω a c x₄) :=
  isACC_toMatrix _

/-- `case312Params ω a c x₄` belongs to `IsCase3` when `a ≠ 0, 1, ω²` and `x₄ ≠ 0`. -/
theorem isCase3_case312Params [Field K] {ω a c x₄ : K}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (haω : a ≠ ω ^ 2) (hx₄ : x₄ ≠ 0) :
    IsCase3 (case312Params ω a c x₄) := by
  rw [isCase3_iff]
  have h1 : ω ^ 2 - a ≠ 0 := sub_ne_zero.mpr haω.symm
  exact ⟨rfl, rfl, div_ne_zero (mul_ne_zero (mul_ne_zero h1 (sub_ne_zero.mpr ha1)) ha0) hx₄, hx₄⟩

/-- At the boundary value `a = ω²`, `case312Params ω (ω²) c x₄` has `x₃ = 0` and lands in
Support Case 6 (`IsCase6`). -/
theorem isCase6_case312Params_of_eq_sq [Field K] {ω c x₄ : K} (hx₄ : x₄ ≠ 0) :
    IsCase6 (case312Params ω (ω ^ 2) c x₄) := by
  rw [isCase6_iff]; simp [hx₄]

private lemma det_block13_case312Params [Field K] {c : K} (hc : c ≠ 0) (ω a x₄ : K) :
    (block13 (case312Params ω a c x₄)).det = -(ω ^ 2 * a ^ 3) := by
  rw [Matrix.det_fin_three]
  simp only [block13_00, block13_01, block13_02, block13_10, block13_11, block13_12,
    block13_20, block13_21, block13_22, case312Params_a13, case312Params_x1, case312Params_b13,
    case312Params_x2, case312Params_a2, case312Params_x3, case312Params_c13, case312Params_x4,
    case312Params_d13]
  field_simp [hc]; ring

/-- Exact determinant `-(a ^ 9)` of `case312Matrix ω a c x₄` when `ω² + ω + 1 = 0` and `c ≠ 0`. -/
theorem det_case312Matrix [Field K] {ω a c x₄ : K} (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) :
    (case312Matrix ω a c x₄).det = -(a ^ 9) := by
  rw [case312Matrix_def, det_accMatrix, det_block12, det_block23,
    det_block13_case312Params hc ω a x₄]
  simp only [case312Params_a1, case312Params_a12, case312Params_b12, case312Params_c12,
    case312Params_d12, case312Params_a23, case312Params_b23, case312Params_c23,
    case312Params_d23, case312Params_a3]
  have hω6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * (ω - 1) * hω
  field_simp [hc]
  linear_combination -(a ^ 9) * hω6

/-- `case312Matrix ω a c x₄` is invertible whenever `ω² + ω + 1 = 0`, `a ≠ 0`, and `c ≠ 0`. -/
theorem isUnit_case312Matrix [Field K] {ω a c x₄ : K}
    (hω : ω ^ 2 + ω + 1 = 0) (ha : a ≠ 0) (hc : c ≠ 0) :
    IsUnit (case312Matrix ω a c x₄) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_case312Matrix hω hc]
  exact neg_ne_zero.mpr (pow_ne_zero 9 ha)

/-- `case312Matrix ω a c x₄` satisfies the braid Yang–Baxter equation whenever
`ω² + ω + 1 = 0`, `c ≠ 0`, and `x₄ ≠ 0`. -/
theorem braidAnomaly_case312Matrix_eq_zero [Field K] {ω a c x₄ : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) (hx₄ : x₄ ≠ 0) :
    braidAnomaly (case312Matrix ω a c x₄) = 0 := by
  rw [case312Matrix_def, braidAnomaly_eq_zero_iff_eqs109]
  have hω2 : ω ^ 2 = -ω - 1 := by linear_combination hω
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω4 : ω ^ 4 = ω := by linear_combination (ω ^ 2 - ω) * hω
  have hω5 : ω ^ 5 = -ω - 1 := by linear_combination (ω ^ 3 - ω ^ 2 + 1) * hω
  have hω6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * (ω - 1) * hω
  refine eqs109_of_case31_shape rfl rfl rfl rfl rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  all_goals simp only [case312Params_b12, case312Params_c12, case312Params_d12, case312Params_b13,
    case312Params_a2, case312Params_x3, case312Params_c13, case312Params_x4, case312Params_d13,
    case312Params_b23, case312Params_c23, case312Params_d23, case312Params_a3]
  all_goals field_simp [hc, hx₄]
  all_goals ring_nf
  all_goals simp only [hω2, hω3, hω4, hω5, hω6]
  all_goals ring

/-- Characteristic polynomial `(X - 1)^3 (X + ω a)^3 (X - ω a²)^3` of `case312Matrix ω a c x₄`
when `ω² + ω + 1 = 0`, `c ≠ 0`, and `x₄ ≠ 0`. -/
theorem charpoly_case312Matrix [Field K] {ω a c x₄ : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) (hx₄ : x₄ ≠ 0) :
    (case312Matrix ω a c x₄).charpoly =
      (X - 1) ^ 3 * (X + C (ω * a)) ^ 3 * (X - C (ω * a ^ 2)) ^ 3 := by
  rw [case312Matrix_def, charpoly_accMatrix, charpoly_fin_two, charpoly_fin_two,
    charpoly_fin_three, det_block13_case312Params hc ω a x₄]
  simp only [block12_00, block12_01, block12_10, block12_11, block23_00, block23_01, block23_10,
    block23_11, block13_00, block13_01, block13_02, block13_10, block13_11, block13_12,
    block13_20, block13_21, block13_22, case312Params_a1, case312Params_a12, case312Params_b12,
    case312Params_c12, case312Params_d12, case312Params_a13, case312Params_x1, case312Params_b13,
    case312Params_x2, case312Params_a2, case312Params_x3, case312Params_c13, case312Params_x4,
    case312Params_d13, case312Params_a23, case312Params_b23, case312Params_c23, case312Params_d23,
    case312Params_a3]
  have hm12 : (0 : K) * (1 - ω * a) - ω * a / c * c = -(ω * a) := by field_simp [hc]; ring
  have hm23 : (0 : K) * (ω * a * (a - 1)) - a ^ 2 / c * (ω ^ 2 * a * c) = -(ω ^ 2 * a ^ 3) := by
    field_simp [hc]; ring
  have hm13 : ((0 : K) * a - 0 * 0) +
      (0 * ((1 - ω * a) * (1 - a)) - ω ^ 2 * a ^ 2 / c ^ 2 * c ^ 2) +
      (a * ((1 - ω * a) * (1 - a)) - (ω ^ 2 - a) * (a - 1) * a / x₄ * x₄) =
      -(ω * a) + ω * a ^ 2 - ω ^ 2 * a ^ 3 := by
    apply eq_of_sub_eq_zero; field_simp [hc, hx₄]; linear_combination a * (a - 1) ^ 2 * hω
  rw [hm12, hm23, hm13]
  simp only [map_one, map_add, map_sub, map_mul, map_neg, map_pow, zero_add]; ring

/-- At `a = -1`, the eigenvalues `-ω a` and `ω a²` coincide with `ω`, so
`case312Matrix ω (-1) c x₄` has characteristic polynomial `(X - 1)^3 (X - ω)^6`. -/
theorem charpoly_case312Matrix_neg_one [Field K] {ω c x₄ : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) (hx₄ : x₄ ≠ 0) :
    (case312Matrix ω (-1) c x₄).charpoly = (X - 1) ^ 3 * (X - C ω) ^ 6 := by
  rw [charpoly_case312Matrix hω hc hx₄]
  simp only [mul_neg, mul_one, map_neg, neg_sq, one_pow, ← sub_eq_add_neg]; ring

private lemma no_sol_case32_params [Field K] {p : AccParams K}
    (hU : IsUnit p.toMatrix) (hEq : Eqs109 p) (hC : IsCase3 p)
    (ha1 : p.a1 = 1) (ha12_ne : p.a12 ≠ 0) : False := by
  rcases (isCase3_iff p).mp hC with ⟨hx1, hx2, hx3, hx4⟩
  rcases (isUnit_accMatrix_iff p).mp hU with ⟨_, hdet12, _, hdet23, _⟩
  have ha23_eq : p.a23 = p.a12 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hEq.a16).resolve_left (mul_ne_zero hx3 hx4))).symm
  have hb13_eq : p.b13 = p.b12 ^ 2 := by
    have h := hEq.a94; simp only [hx1, ha1, zero_mul, zero_add, mul_one] at h
    linear_combination (mul_eq_zero.mp h).resolve_left hx4
  have hc13_eq : p.c13 = p.c12 ^ 2 := by
    have h := hEq.a104; simp only [hx2, ha1, zero_mul, zero_add, one_mul] at h
    linear_combination (mul_eq_zero.mp h).resolve_left hx3
  have hb12 : p.b12 = 0 := by
    have h := hEq.a42; rw [ha1, one_mul, hb13_eq] at h
    have h' : p.a12 * p.b12 ^ 2 = 0 := by
      linear_combination -((mul_eq_zero.mp h).resolve_left hx3)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left ha12_ne)
  have hc12 : p.c12 = 0 := by
    have h := hEq.a46; rw [ha1, one_mul, hc13_eq] at h
    have h' : p.a12 * p.c12 ^ 2 = 0 := by
      linear_combination -((mul_eq_zero.mp h).resolve_left hx4)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left ha12_ne)
  have hb13 : p.b13 = 0 := by rw [hb13_eq, hb12, zero_pow (by decide)]
  rw [det_block12, hb12, zero_mul, sub_zero] at hdet12
  have hd12_ne : p.d12 ≠ 0 := right_ne_zero_of_mul hdet12
  have ha12 : p.a12 = 1 := by
    have h := hEq.a29; rw [ha1, hb12, mul_zero, sub_zero] at h
    exact sub_eq_zero.mp (by linear_combination -((mul_eq_zero.mp h).resolve_left ha12_ne))
  have hd12 : p.d12 = 1 := by
    have h := hEq.a31; rw [ha1, hb12, mul_zero, sub_zero] at h
    exact sub_eq_zero.mp (by linear_combination -((mul_eq_zero.mp h).resolve_left hd12_ne))
  have ha23 : p.a23 = 1 := ha23_eq.trans ha12
  have hb23 : p.b23 = 0 := by
    have h := hEq.a44; simp only [hb13, mul_zero, sub_zero, zero_sub] at h
    exact sq_eq_zero_iff.mp (neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx3))
  have hd13_eq : p.d13 = 1 - p.a2 := by
    have h := hEq.a68
    simp only [ha1, hd12, hx1, zero_mul, sub_zero, one_mul, mul_one] at h
    linear_combination -((mul_eq_zero.mp h).resolve_left hx4)
  have ha2 : p.a2 = 1 := by
    have h := hEq.a100
    simp only [hx1, ha23, hb23, hd13_eq, zero_mul, zero_add, one_mul, sub_zero] at h
    have h' : (p.a2 - 1) ^ 2 = 0 := by linear_combination (mul_eq_zero.mp h).resolve_left hx4
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h')
  have hd13 : p.d13 = 0 := by rw [hd13_eq, ha2, sub_self]
  have h50 := hEq.a50
  simp only [ha23, hx2, hd13, zero_mul, mul_one, sub_zero, add_zero] at h50
  exact mul_ne_zero hx3 hx4 h50

/-- Support Case 3 with `a₁₂ ≠ 0` admits no invertible ACC braid solutions. -/
theorem no_sol_case32 [Field K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hC : IsCase3 (AccParams.ofMatrix M))
    (ha12 : (AccParams.ofMatrix M).a12 ≠ 0) :
    braidAnomaly M ≠ 0 := by
  intro hYB
  set p := AccParams.ofMatrix M
  have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
  have ha1_ne : p.a1 ≠ 0 := ((isUnit_accMatrix_iff p).mp (hpM.symm ▸ hU)).1
  let c : Kˣ := Units.mk0 p.a1⁻¹ (inv_ne_zero ha1_ne)
  set p' := scaleParams (c : K) p
  have hU' : IsUnit p'.toMatrix := by
    rw [toMatrix_scaleParams, hpM]; exact (isUnit_scaleMatrix c).mpr hU
  have hYB' : braidAnomaly p'.toMatrix = 0 := by
    rw [toMatrix_scaleParams, hpM, braidAnomaly_scaleMatrix, hYB, smul_zero]
  have hEq' : Eqs109 p' := (braidAnomaly_eq_zero_iff_eqs109 p').mp hYB'
  have hC' : IsCase3 p' := (isCase3_scaleParams_iff c.ne_zero p).mpr hC
  have ha1' : p'.a1 = 1 := by dsimp [p']; rw [scaleParams_def]; exact inv_mul_cancel₀ ha1_ne
  have ha12' : p'.a12 ≠ 0 := by
    dsimp [p']; rw [scaleParams_def]; exact mul_ne_zero c.ne_zero ha12
  exact no_sol_case32_params hU' hEq' hC' ha1' ha12'

private lemma case3_params_classification [Field K] {p : AccParams K}
    (hU : IsUnit p.toMatrix) (hEq : Eqs109 p) (hC : IsCase3 p) (ha1 : p.a1 = 1) :
    (∃ a c x₄ : K, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ p = case311Params a c x₄) ∨
      (∃ ω a c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ ω ^ 2 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        p = case312Params ω a c x₄) := by
  by_cases ha12_ne : p.a12 ≠ 0
  · exact False.elim (no_sol_case32_params hU hEq hC ha1 ha12_ne)
  push Not at ha12_ne
  have ha12 : p.a12 = 0 := ha12_ne
  rcases (isCase3_iff p).mp hC with ⟨hx1, hx2, hx3, hx4⟩
  rcases (isUnit_accMatrix_iff p).mp hU with ⟨_, hdet12, hdet13, _, _⟩
  have ha23 : p.a23 = 0 := by
    have h := (sub_eq_zero.mp ((mul_eq_zero.mp hEq.a16).resolve_left (mul_ne_zero hx3 hx4))).symm
    exact h.trans ha12
  have hb13 : p.b13 = p.b12 ^ 2 := by
    have h := hEq.a94; simp only [hx1, ha1, zero_mul, zero_add, mul_one] at h
    linear_combination (mul_eq_zero.mp h).resolve_left hx4
  have hc13 : p.c13 = p.c12 ^ 2 := by
    have h := hEq.a104; simp only [hx2, ha1, zero_mul, zero_add, one_mul] at h
    linear_combination (mul_eq_zero.mp h).resolve_left hx3
  rw [det_block12, ha12, zero_mul, zero_sub] at hdet12
  have hu_ne : p.b12 * p.c12 ≠ 0 := neg_ne_zero.mp hdet12
  have hb12_ne : p.b12 ≠ 0 := left_ne_zero_of_mul hu_ne
  have hc12_ne : p.c12 ≠ 0 := right_ne_zero_of_mul hu_ne
  have ha13 : p.a13 = 0 := by
    have h := hEq.a78
    simp only [hx2, ha12, zero_mul, zero_add, neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx3 hc12_ne)
  rw [Matrix.det_fin_three, block13_00, block13_01, block13_02, block13_10, block13_11,
    block13_20, ha13, hx1, hx2] at hdet13
  have ha2_ne : p.a2 ≠ 0 := fun ha2_zero ↦ hdet13 (by rw [ha2_zero]; ring)
  set a := p.a2
  set c := p.c12
  set u := p.b12 * p.c12
  have hd12 : p.d12 = 1 - u := by
    have h := hEq.a41; rw [ha1, hb13] at h
    have h' : p.b12 * (1 - u - p.d12) = 0 := by
      dsimp [u]; linear_combination (mul_eq_zero.mp h).resolve_left hx3
    linear_combination -((mul_eq_zero.mp h').resolve_left hb12_ne)
  have hd13 : p.d13 = (1 - a) * (1 - u) := by
    have h := hEq.a76
    simp only [hx2, ha1, hd12, zero_mul, zero_add, one_mul] at h
    linear_combination (mul_eq_zero.mp h).resolve_left hx3
  have hb23_rel : p.b23 * c = a ^ 2 := by
    have h := hEq.a100
    simp only [hx1, ha23, zero_mul, zero_add, neg_zero] at h
    linear_combination -((mul_eq_zero.mp h).resolve_left hx4)
  have hb23 : p.b23 = a ^ 2 / c := (eq_div_iff hc12_ne).mpr hb23_rel
  have hc23_rel : p.b12 * p.c23 = a ^ 2 := by
    have h := hEq.a101
    simp only [hx1, ha12, zero_mul, zero_add, neg_zero] at h
    linear_combination -((mul_eq_zero.mp h).resolve_left hx4)
  have ha3_rel : u ^ 2 * p.a3 = a ^ 4 := by
    have h := hEq.a95; simp only [hx1, hb13, zero_mul, zero_add] at h
    have h' := (mul_eq_zero.mp h).resolve_left hx4
    dsimp [u, c] at hb23_rel ⊢
    linear_combination p.c12 ^ 2 * h' + (p.b23 * p.c12 + a ^ 2) * hb23_rel
  have hd23_rel : u ^ 2 * p.d23 = a ^ 4 - u ^ 3 := by
    have h := hEq.a43; rw [hb13] at h
    have h' := (mul_eq_zero.mp h).resolve_left hx3
    have hcomb : (p.b23 * c) * (u ^ 2 * p.d23 - (a ^ 4 - u ^ 3)) = 0 := by
      dsimp [u, c] at ha3_rel hc23_rel hb23_rel ⊢
      linear_combination u ^ 2 * p.c12 * h' + p.b23 * p.c12 * ha3_rel -
        p.b12 ^ 3 * p.c12 ^ 3 * hc23_rel + p.b12 ^ 3 * p.c12 ^ 3 * hb23_rel
    rw [hb23_rel] at hcomb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (pow_ne_zero 2 ha2_ne))
  have h82_fac : (a ^ 2 - u) * (a ^ 2 + a * u + u ^ 2) = 0 := by
    have h := hEq.a82; rw [hd12] at h
    have h' := (mul_eq_zero.mp h).resolve_left hx3
    have hcomb : -u * ((a ^ 2 - u) * (a ^ 2 + a * u + u ^ 2)) = 0 := by
      dsimp [u, c] at hb23_rel hd23_rel ⊢
      linear_combination u ^ 2 * c * h' + (a - 1 + u) * u ^ 2 * hb23_rel + u * hd23_rel
    exact (mul_eq_zero.mp hcomb).resolve_left (neg_ne_zero.mpr hu_ne)
  have h92_rel : p.x3 * p.x4 * a = u * (1 - u) * p.d23 := by
    have h := hEq.a92; rw [ha12, hb13, hc13] at h
    dsimp [u, a]; linear_combination h
  rcases mul_eq_zero.mp h82_fac with hu_eq | hquad
  · left
    have hu : u = a ^ 2 := (sub_eq_zero.mp hu_eq).symm
    have hb12 : p.b12 = a ^ 2 / c := by rw [eq_div_iff hc12_ne]; dsimp [u, c] at hu; exact hu
    have hb13' : p.b13 = a ^ 4 / c ^ 2 := by rw [hb13, hb12]; ring
    have hd12' : p.d12 = 1 - a ^ 2 := by rw [hd12, hu]
    have hd13' : p.d13 = (a + 1) * (a - 1) ^ 2 := by rw [hd13, hu]; ring
    have hc23' : p.c23 = c := by
      apply mul_left_cancel₀ hb12_ne
      rw [hc23_rel]; dsimp [u, c] at hu; exact hu.symm
    have ha3' : p.a3 = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hu_ne); rw [ha3_rel, hu]; ring
    have hd23' : p.d23 = 1 - a ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hu_ne); rw [hd23_rel, hu]; ring
    have hx3_rel : p.x3 * p.x4 = a * (a ^ 2 - 1) ^ 2 := by
      apply mul_right_cancel₀ ha2_ne; rw [h92_rel, hu, hd23']; ring
    have hx3' : p.x3 = a * (a ^ 2 - 1) ^ 2 / p.x4 := (eq_div_iff hx4).mpr hx3_rel
    have ha2_sq_ne : a ^ 2 - 1 ≠ 0 := fun h0 ↦ hx3 (by rw [hx3', h0]; simp)
    have ha1_ne1 : a ≠ 1 := fun h1 ↦ ha2_sq_ne (by rw [h1]; ring)
    have ha_neg1 : a ≠ -1 := fun h1 ↦ ha2_sq_ne (by rw [h1]; ring)
    refine ⟨a, c, p.x4, ha2_ne, ha1_ne1, ha_neg1, hc12_ne, hx4, ?_⟩
    ext <;> simp [ha1, ha12, hb12, hd12', ha13, hx1, hb13', hx2, hx3', hc13, hd13',
      ha23, hb23, hc23', hd23', ha3', a, c]
  · right
    obtain ⟨ω, huω⟩ : ∃ ω : K, u = ω * a := ⟨u / a, (div_mul_cancel₀ _ ha2_ne).symm⟩
    have hω : ω ^ 2 + ω + 1 = 0 := by
      have h' : a ^ 2 * (ω ^ 2 + ω + 1) = 0 := by rw [huω] at hquad; linear_combination hquad
      exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 ha2_ne)
    have hω3 : ω ^ 3 = 1 := omega_cubed_eq_one hω
    have hb12 : p.b12 = ω * a / c := by rw [eq_div_iff hc12_ne]; dsimp [u, c] at huω; exact huω
    have hb13' : p.b13 = ω ^ 2 * a ^ 2 / c ^ 2 := by rw [hb13, hb12]; ring
    have hd12' : p.d12 = 1 - ω * a := by rw [hd12, huω]
    have hd13' : p.d13 = (1 - ω * a) * (1 - a) := by rw [hd13, huω]; ring
    have hc23' : p.c23 = ω ^ 2 * a * c := by
      apply mul_left_cancel₀ hb12_ne
      rw [hc23_rel]
      have hbc : p.b12 * c = ω * a := huω
      linear_combination -ω ^ 2 * a * hbc - a ^ 2 * hω3
    have ha3' : p.a3 = ω * a ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hu_ne)
      rw [ha3_rel, huω]
      linear_combination -(a ^ 4) * hω3
    have hd23' : p.d23 = ω * a * (a - 1) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hu_ne)
      rw [hd23_rel, huω]
      linear_combination -(a ^ 3 * (a - 1) + a ^ 3) * hω3
    have hx3_rel : p.x3 * p.x4 = (ω ^ 2 - a) * (a - 1) * a := by
      apply mul_right_cancel₀ ha2_ne
      rw [h92_rel, huω, hd23']
      linear_combination -(a ^ 3 * (a - 1)) * hω3
    have hx3' : p.x3 = (ω ^ 2 - a) * (a - 1) * a / p.x4 := (eq_div_iff hx4).mpr hx3_rel
    have ha1_ne1 : a ≠ 1 := fun h1 ↦ hx3 (by rw [hx3', h1]; simp)
    have haω_ne : a ≠ ω ^ 2 := fun h1 ↦ hx3 (by rw [hx3', h1]; simp)
    refine ⟨ω, a, c, p.x4, hω, ha2_ne, ha1_ne1, haω_ne, hc12_ne, hx4, ?_⟩
    ext <;> simp [ha1, ha12, hb12, hd12', ha13, hx1, hb13', hx2, hx3', hc13, hd13',
      ha23, hb23, hc23', hd23', ha3', a, c]

/-- Normalized Case 3 classification (`a₁ = 1`): every invertible ACC braid solution in `IsCase3`
with `(AccParams.ofMatrix M).a1 = 1` belongs either to `case311Matrix` (`a ≠ 0, 1, -1`) or to
`case312Matrix` (`ω² + ω + 1 = 0`, `a ≠ 0, 1, ω²`). -/
theorem case3_complete_normalized [Field K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hYB : braidAnomaly M = 0)
    (hC : IsCase3 (AccParams.ofMatrix M)) (ha1 : (AccParams.ofMatrix M).a1 = 1) :
    (∃ a c x₄ : K, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case311Matrix a c x₄) ∨
      (∃ ω a c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ ω ^ 2 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case312Matrix ω a c x₄) := by
  set p := AccParams.ofMatrix M
  have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
  rw [← hpM] at hU hYB
  have hEq : Eqs109 p := (braidAnomaly_eq_zero_iff_eqs109 p).mp hYB
  rcases case3_params_classification hU hEq hC ha1 with
    ⟨a, c, x₄, ha0, ha1', ha_neg1, hc, hx4, hp_eq⟩ |
    ⟨ω, a, c, x₄, hω, ha0, ha1', haω, hc, hx4, hp_eq⟩
  · left
    exact ⟨a, c, x₄, ha0, ha1', ha_neg1, hc, hx4, by rw [← hpM, hp_eq, ← case311Matrix_def]⟩
  · right
    exact ⟨ω, a, c, x₄, hω, ha0, ha1', haω, hc, hx4, by rw [← hpM, hp_eq, ← case312Matrix_def]⟩

/-- Complete classification of Support Case 3 (`x₁ = x₂ = 0` and `x₃ x₄ ≠ 0`) up to overall
nonzero scalar rescaling over an arbitrary field `K`. -/
theorem case3_complete [Field K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hYB : braidAnomaly M = 0)
    (hC : IsCase3 (AccParams.ofMatrix M)) :
    ∃ c₀ : Kˣ,
      (∃ a c x₄ : K, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        scaleMatrix (c₀ : K) M = case311Matrix a c x₄) ∨
      (∃ ω a c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ ω ^ 2 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        scaleMatrix (c₀ : K) M = case312Matrix ω a c x₄) := by
  set p := AccParams.ofMatrix M
  have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
  have ha1_ne : p.a1 ≠ 0 := ((isUnit_accMatrix_iff p).mp (hpM.symm ▸ hU)).1
  let c₀ : Kˣ := Units.mk0 p.a1⁻¹ (inv_ne_zero ha1_ne)
  set M' := scaleMatrix (c₀ : K) M
  have hACC' : IsACC M' := isACC_scaleMatrix (c₀ : K) hACC
  have hU' : IsUnit M' := (isUnit_scaleMatrix c₀).mpr hU
  have hYB' : braidAnomaly M' = 0 := by rw [braidAnomaly_scaleMatrix, hYB, smul_zero]
  have hC' : IsCase3 (AccParams.ofMatrix M') := by
    rw [ofMatrix_scaleMatrix, isCase3_scaleParams_iff c₀.ne_zero]; exact hC
  have ha1' : (AccParams.ofMatrix M').a1 = 1 := by
    rw [ofMatrix_scaleMatrix, scaleParams_def]; exact inv_mul_cancel₀ ha1_ne
  exact ⟨c₀, case3_complete_normalized hACC' hU' hYB' hC' ha1'⟩

end Case3

end Papers.arxiv_2310_03816
