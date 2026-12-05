module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoce Xin, Xinyu Xu, "A polynomial time
   algorithm for calculating Fourier-Dedekind sums", arXiv:2303.01185,
   https://arxiv.org/abs/2303.01185v1, DOI: https://doi.org/10.1080/10586458.2024.2364264.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01185.GeneratingSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Example, Simple-Cone Decomposition, and Source Discrepancies Verification

This module formalizes Example 6 (lines 291–329) and the Appendix benchmark of Guoce Xin and Xinyu
Xu, *A polynomial time algorithm for calculating Fourier-Dedekind sums* (`arXiv:2303.01185`,
`arXiv:2303.01185v1`), computing $s_4(4, 3, 5; 7) = 1/7$, $s_{-3}(4, 3, 5; 7) = 1/7$, and
$s_{111}(2, 3; 5) = -1/5$:

- Exact definition of the five-term rational function `example6RationalExpr z₁ z₂ z₃` from lines
  298–309 of `FDsums4.tex`, together with its explicit representation as a five-term sum of
  `simpleConeTerm` summands (`example6RationalExpr_eq_sum_simpleConeTerm`).
- Algebraic verification that `example6RationalExpr z₁ z₂ z₃` agrees identically with
  `paramFourierDedekindCT 4 ![4, 5, 3] 7 ![z₁, z₂, z₃]` away from the eight denominator hyperplanes
  (`example6RationalExpr_eq_paramCT`).
- Exact limit evaluation both along the generic line $(1 + t, 1 + 2 t, 1 + 3 t)$
  (`tendsto_example6RationalExpr_sub_seventh_linearPath`) and over the full three-variable Zariski-
  open punctured neighborhood `example6ValidSet` in $\mathbb{C}^3$
  (`example6ValidSet_nhdsWithin_neBot`, `tendsto_example6RationalExpr_sub_seventh_nhdsWithin`),
  yielding `fourierDedekindSum 4 ![4, 3, 5] 7 = 1 / 7` (`fourierDedekindSum_example6`) and the
  negative-index companion `fourierDedekindSum (-3) ![4, 3, 5] 7 = 1 / 7`
  (`fourierDedekindSum_example6_neg`).
- Formal verification of the printed discrepancy in Example 6 (lines 313 and 325 of `FDsums4.tex`),
  where the factor $1 / b = 1 / 7$ is omitted in front of $\frac{1}{(1 - z_1)(1 - z_2)(1 - z_3)}$:
  both `example6_unscaled_not_tendsto` and `paramCT_example6_unscaled_not_tendsto` prove that the
  unscaled expression fails to converge to any finite complex limit $L$.
- Exact evaluation of the Appendix Maple benchmark `fourierDedekindSum 111 ![2, 3] 5 = -1 / 5`
  (`fourierDedekindSum_maple1_example`).

## Main declarations

- `Papers.arxiv_2303_01185.example6RationalExpr`,
  `Papers.arxiv_2303_01185.example6RationalExpr_eq_sum_simpleConeTerm`,
  `Papers.arxiv_2303_01185.example6RationalExpr_eq_paramCT`
- `Papers.arxiv_2303_01185.tendsto_example6RationalExpr_sub_seventh_linearPath`,
  `Papers.arxiv_2303_01185.example6ValidSet_nhdsWithin_neBot`,
  `Papers.arxiv_2303_01185.tendsto_example6RationalExpr_sub_seventh_nhdsWithin`
- `Papers.arxiv_2303_01185.fourierDedekindSum_example6`,
  `Papers.arxiv_2303_01185.fourierDedekindSum_example6_neg`,
  `Papers.arxiv_2303_01185.fourierDedekindSum_maple1_example`
- `Papers.arxiv_2303_01185.example6_unscaled_not_tendsto`,
  `Papers.arxiv_2303_01185.paramCT_example6_unscaled_not_tendsto`

## Source correspondence

- `FDsums4.tex`:
  - Example 6 (lines 291–329): `Papers.arxiv_2303_01185.example6RationalExpr`,
    `Papers.arxiv_2303_01185.example6RationalExpr_eq_sum_simpleConeTerm`,
    `Papers.arxiv_2303_01185.example6RationalExpr_eq_paramCT`,
    `Papers.arxiv_2303_01185.tendsto_example6RationalExpr_sub_seventh_linearPath`,
    `Papers.arxiv_2303_01185.tendsto_example6RationalExpr_sub_seventh_nhdsWithin`,
    `Papers.arxiv_2303_01185.fourierDedekindSum_example6`,
    `Papers.arxiv_2303_01185.example6_unscaled_not_tendsto`,
    `Papers.arxiv_2303_01185.paramCT_example6_unscaled_not_tendsto`.
  - Appendix benchmark (`FDsums3Maple1.pdf`, lines (1)–(3)):
    `Papers.arxiv_2303_01185.fourierDedekindSum_maple1_example`.

## Formalization Notes

- In Example 6 (`FDsums4.tex`, lines 313 and 325, `arXiv:2303.01185v1`), the subtracted pole term
  is printed as `1 / ((1 - z₁)(1 - z₂)(1 - z₃))` rather than `1 / (7 (1 - z₁)(1 - z₂)(1 - z₃))`
  (omitting the factor `1 / b = 1 / 7` from Corollary 4). Both
  `Papers.arxiv_2303_01185.example6_unscaled_not_tendsto` and
  `Papers.arxiv_2303_01185.paramCT_example6_unscaled_not_tendsto` prove that the unscaled
  expression diverges at `z = (1, 1, 1)` rather than converging to `1 / 7`.
-/

public section

open Finset Filter Topology

namespace Papers.arxiv_2303_01185

/-! ### 1. The five-term rational function and simple-cone decomposition for $s_4(4, 3, 5; 7)$ -/

section Example6Expr

/-- The five-term rational function $Q_z(z_1, z_2, z_3)$ for $s_4(4, 3, 5; 7)$ (with factors
ordered $(4, 5, 3)$, lines 298–309 of `FDsums4.tex`). -/
def example6RationalExpr {K : Type*} [Field K] (z₁ z₂ z₃ : K) : K :=
  z₁ ^ 9 / ((z₁ ^ 3 - z₂) * (z₁ * z₃ - 1) * (z₁ ^ 7 - 1)) -
  z₃ / ((z₁ * z₃ - 1) * (z₂ * z₃ ^ 3 - 1) * (z₃ ^ 7 - 1)) -
  z₁ ^ 3 * z₂ ^ 2 / ((z₁ * z₃ - 1) * (z₁ * z₂ ^ 2 - 1) * (z₁ ^ 3 - z₂)) -
  z₂ ^ 2 * z₃ / ((z₁ * z₃ - 1) * (z₂ ^ 2 - z₃) * (z₂ * z₃ ^ 3 - 1)) +
  z₂ ^ 4 / ((z₁ * z₂ ^ 2 - 1) * (z₂ ^ 2 - z₃) * (z₂ ^ 7 - 1))

/-- Definitional unfolding of `example6RationalExpr`. -/
theorem example6RationalExpr_def {K : Type*} [Field K] (z₁ z₂ z₃ : K) :
    example6RationalExpr z₁ z₂ z₃ =
      z₁ ^ 9 / ((z₁ ^ 3 - z₂) * (z₁ * z₃ - 1) * (z₁ ^ 7 - 1)) -
      z₃ / ((z₁ * z₃ - 1) * (z₂ * z₃ ^ 3 - 1) * (z₃ ^ 7 - 1)) -
      z₁ ^ 3 * z₂ ^ 2 / ((z₁ * z₃ - 1) * (z₁ * z₂ ^ 2 - 1) * (z₁ ^ 3 - z₂)) -
      z₂ ^ 2 * z₃ / ((z₁ * z₃ - 1) * (z₂ ^ 2 - z₃) * (z₂ * z₃ ^ 3 - 1)) +
      z₂ ^ 4 / ((z₁ * z₂ ^ 2 - 1) * (z₂ ^ 2 - z₃) * (z₂ ^ 7 - 1)) := by
  rfl

/-- Coefficients `c_i ∈ K` of the five `simpleConeTerm` summands of `example6RationalExpr`. -/
def example6ConeCoeff {K : Type*} [Field K] : Fin 5 → K :=
  ![1, 1, -1, -1, 1]

/-- Numerator exponent vectors `u_i ∈ ℤ³` of the five `simpleConeTerm` summands of
`example6RationalExpr`. -/
def example6ConeShift : Fin 5 → Fin 3 → ℤ :=
  ![![6, 0, 0], ![0, 0, 1], ![0, 2, 0], ![0, 0, 1], ![0, 2, 0]]

/-- Denominator ray-generator matrices `β_i : Fin 3 → Fin 3 → ℤ` of the five `simpleConeTerm`
summands of `example6RationalExpr`. -/
def example6ConeRays : Fin 5 → Fin 3 → Fin 3 → ℤ :=
  ![![![-3, 1, 0], ![1, 0, 1], ![7, 0, 0]],
    ![![1, 0, 1], ![0, 1, 3], ![0, 0, 7]],
    ![![1, 0, 1], ![1, 2, 0], ![-3, 1, 0]],
    ![![1, 0, 1], ![0, -2, 1], ![0, 1, 3]],
    ![![1, 2, 0], ![0, -2, 1], ![0, 7, 0]]]

/-- On `(Kˣ)² × K` (`z₁ ≠ 0`, `z₂ ≠ 0`), `example6RationalExpr z₁ z₂ z₃` is identically the
five-term sum of Barvinok simple-cone rational functions `simpleConeTerm`. -/
theorem example6RationalExpr_eq_sum_simpleConeTerm {K : Type*} [Field K] {z₁ z₂ : K} (z₃ : K)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    example6RationalExpr z₁ z₂ z₃ =
      ∑ i : Fin 5,
        simpleConeTerm (example6ConeCoeff i) (example6ConeShift i) (example6ConeRays i)
          ![z₁, z₂, z₃] := by
  rw [Fin.sum_univ_five]
  simp only [simpleConeTerm_def, example6ConeCoeff, example6ConeShift, example6ConeRays,
    Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, zpow_zero, zpow_one, mul_one, one_mul, example6RationalExpr_def]
  have hz₁3 : z₁ ^ 3 ≠ 0 := pow_ne_zero 3 hz₁
  have hz₂2 : z₂ ^ 2 ≠ 0 := pow_ne_zero 2 hz₂
  have hp1 : z₁ ^ (-3 : ℤ) = (z₁ ^ 3)⁻¹ := by norm_num [zpow_neg]
  have hp2 : z₂ ^ (-2 : ℤ) = (z₂ ^ 2)⁻¹ := by norm_num [zpow_neg]
  have hpos : z₁ ^ (6 : ℤ) = z₁ ^ 6 ∧ z₁ ^ (7 : ℤ) = z₁ ^ 7 ∧ z₂ ^ (2 : ℤ) = z₂ ^ 2 ∧
      z₂ ^ (7 : ℤ) = z₂ ^ 7 ∧ z₃ ^ (3 : ℤ) = z₃ ^ 3 ∧ z₃ ^ (7 : ℤ) = z₃ ^ 7 := by
    norm_num
  rw [hp1, hp2, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.1, hpos.2.2.2.2.2]
  have hd₁ : (1 - (z₁ ^ 3)⁻¹ * z₂) * z₁ ^ 3 = z₁ ^ 3 - z₂ := by field_simp [hz₁]
  have hd₂ : (1 - (z₂ ^ 2)⁻¹ * z₃) * z₂ ^ 2 = z₂ ^ 2 - z₃ := by field_simp [hz₂]
  have t0 : z₁ ^ 6 / ((1 - (z₁ ^ 3)⁻¹ * z₂) * (1 - z₁ * z₃) * (1 - z₁ ^ 7)) =
      z₁ ^ 9 / ((z₁ ^ 3 - z₂) * (z₁ * z₃ - 1) * (z₁ ^ 7 - 1)) := by
    rw [← mul_div_mul_right (z₁ ^ 6) _ hz₁3]
    have hden : (1 - (z₁ ^ 3)⁻¹ * z₂) * (1 - z₁ * z₃) * (1 - z₁ ^ 7) * z₁ ^ 3 =
        ((1 - (z₁ ^ 3)⁻¹ * z₂) * z₁ ^ 3) * ((1 - z₁ * z₃) * (1 - z₁ ^ 7)) := by ring
    rw [hden, hd₁]; congr 1 <;> ring
  have t1 : z₃ / ((1 - z₁ * z₃) * (1 - z₂ * z₃ ^ 3) * (1 - z₃ ^ 7)) =
      -(z₃ / ((z₁ * z₃ - 1) * (z₂ * z₃ ^ 3 - 1) * (z₃ ^ 7 - 1))) := by
    have hden : (1 - z₁ * z₃) * (1 - z₂ * z₃ ^ 3) * (1 - z₃ ^ 7) =
        -((z₁ * z₃ - 1) * (z₂ * z₃ ^ 3 - 1) * (z₃ ^ 7 - 1)) := by ring
    rw [hden, div_neg]
  have t2 : (-1 * z₂ ^ 2) / ((1 - z₁ * z₃) * (1 - z₁ * z₂ ^ 2) * (1 - (z₁ ^ 3)⁻¹ * z₂)) =
      -(z₁ ^ 3 * z₂ ^ 2 / ((z₁ * z₃ - 1) * (z₁ * z₂ ^ 2 - 1) * (z₁ ^ 3 - z₂))) := by
    rw [← mul_div_mul_right (-1 * z₂ ^ 2) _ hz₁3]
    have hden : (1 - z₁ * z₃) * (1 - z₁ * z₂ ^ 2) * (1 - (z₁ ^ 3)⁻¹ * z₂) * z₁ ^ 3 =
        (1 - z₁ * z₃) * (1 - z₁ * z₂ ^ 2) * ((1 - (z₁ ^ 3)⁻¹ * z₂) * z₁ ^ 3) := by ring
    rw [hden, hd₁]
    have hnum : -1 * z₂ ^ 2 * z₁ ^ 3 = -(z₁ ^ 3 * z₂ ^ 2) := by ring
    have hden' : (1 - z₁ * z₃) * (1 - z₁ * z₂ ^ 2) * (z₁ ^ 3 - z₂) =
        (z₁ * z₃ - 1) * (z₁ * z₂ ^ 2 - 1) * (z₁ ^ 3 - z₂) := by ring
    rw [hnum, hden', neg_div]
  have t3 : (-1 * z₃) / ((1 - z₁ * z₃) * (1 - (z₂ ^ 2)⁻¹ * z₃) * (1 - z₂ * z₃ ^ 3)) =
      -(z₂ ^ 2 * z₃ / ((z₁ * z₃ - 1) * (z₂ ^ 2 - z₃) * (z₂ * z₃ ^ 3 - 1))) := by
    rw [← mul_div_mul_right (-1 * z₃) _ hz₂2]
    have hden : (1 - z₁ * z₃) * (1 - (z₂ ^ 2)⁻¹ * z₃) * (1 - z₂ * z₃ ^ 3) * z₂ ^ 2 =
        (1 - z₁ * z₃) * ((1 - (z₂ ^ 2)⁻¹ * z₃) * z₂ ^ 2) * (1 - z₂ * z₃ ^ 3) := by ring
    rw [hden, hd₂]
    have hnum : -1 * z₃ * z₂ ^ 2 = -(z₂ ^ 2 * z₃) := by ring
    have hden' : (1 - z₁ * z₃) * (z₂ ^ 2 - z₃) * (1 - z₂ * z₃ ^ 3) =
        (z₁ * z₃ - 1) * (z₂ ^ 2 - z₃) * (z₂ * z₃ ^ 3 - 1) := by ring
    rw [hnum, hden', neg_div]
  have t4 : z₂ ^ 2 / ((1 - z₁ * z₂ ^ 2) * (1 - (z₂ ^ 2)⁻¹ * z₃) * (1 - z₂ ^ 7)) =
      z₂ ^ 4 / ((z₁ * z₂ ^ 2 - 1) * (z₂ ^ 2 - z₃) * (z₂ ^ 7 - 1)) := by
    rw [← mul_div_mul_right (z₂ ^ 2) _ hz₂2]
    have hden : (1 - z₁ * z₂ ^ 2) * (1 - (z₂ ^ 2)⁻¹ * z₃) * (1 - z₂ ^ 7) * z₂ ^ 2 =
        (1 - z₁ * z₂ ^ 2) * ((1 - (z₂ ^ 2)⁻¹ * z₃) * z₂ ^ 2) * (1 - z₂ ^ 7) := by ring
    rw [hden, hd₂]; congr 1 <;> ring
  rw [t0, t1, t2, t3, t4]
  ring

private def example6BoxNum {R : Type*} [CommRing R] (z₁ z₂ z₃ : R) : R :=
  ∑ r₁ : Fin 7, ∑ r₂ : Fin 7, ∑ r₃ : Fin 7,
    if 7 ∣ 4 + 4 * (r₁ : ℕ) + 5 * (r₂ : ℕ) + 3 * (r₃ : ℕ) then
      z₁ ^ (r₁ : ℕ) * z₂ ^ (r₂ : ℕ) * z₃ ^ (r₃ : ℕ)
    else 0

private theorem example6_cleared_identity {R : Type*} [CommRing R] (z₁ z₂ z₃ : R) :
    let f₁ := z₁ ^ 3 - z₂
    let f₂ := z₁ * z₃ - 1
    let f₃ := z₁ ^ 7 - 1
    let f₄ := z₂ * z₃ ^ 3 - 1
    let f₅ := z₃ ^ 7 - 1
    let f₆ := z₁ * z₂ ^ 2 - 1
    let f₇ := z₂ ^ 2 - z₃
    let f₈ := z₂ ^ 7 - 1
    z₁ ^ 9 * (f₄ * f₅ * f₆ * f₇ * f₈) -
      z₃ * (f₁ * f₃ * f₆ * f₇ * f₈) -
      z₁ ^ 3 * z₂ ^ 2 * (f₃ * f₄ * f₅ * f₇ * f₈) -
      z₂ ^ 2 * z₃ * (f₁ * f₃ * f₅ * f₆ * f₈) +
      z₂ ^ 4 * (f₁ * f₂ * f₃ * f₄ * f₅) =
    -(example6BoxNum z₁ z₂ z₃ * (f₁ * f₂ * f₄ * f₆ * f₇)) := by
  dsimp only [example6BoxNum]
  simp only [Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private theorem example6_box_sum_eq (z₁ z₂ z₃ : ℂ) :
    (∑ r : Fin 3 → Fin 7,
      if ((7 : ℕ) : ℤ) ∣ (4 : ℤ) + ∑ j : Fin 3, ((![4, 5, 3] : Fin 3 → ℕ) j : ℤ) * (r j : ℕ) then
        ∏ j : Fin 3, (![z₁, z₂, z₃] : Fin 3 → ℂ) j ^ (r j : ℕ)
      else 0) =
    example6BoxNum z₁ z₂ z₃ := by
  let e : (Fin 3 → Fin 7) ≃ Fin 7 × Fin 7 × Fin 7 :=
    { toFun := fun r ↦ (r 0, r 1, r 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      left_inv := fun r ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, example6BoxNum, Fin.sum_univ_three,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦
    Finset.sum_congr rfl fun r₃ _ ↦ ?_
  have hcast : ((4 : ℤ) + (((4 : ℕ) : ℤ) * (r₁ : ℕ) + ((5 : ℕ) : ℤ) * (r₂ : ℕ) +
        ((3 : ℕ) : ℤ) * (r₃ : ℕ))) =
      ((4 + 4 * (r₁ : ℕ) + 5 * (r₂ : ℕ) + 3 * (r₃ : ℕ) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcast]
  simp only [Int.ofNat_dvd]

/-- Whenever none of the eight denominator factors vanishes, the five-term rational function
`example6RationalExpr z₁ z₂ z₃` agrees identically with
`paramFourierDedekindCT 4 ![4, 5, 3] 7 ![z₁, z₂, z₃]`. -/
theorem example6RationalExpr_eq_paramCT (z₁ z₂ z₃ : ℂ)
    (hf₁ : z₁ ^ 3 - z₂ ≠ 0) (hf₂ : z₁ * z₃ - 1 ≠ 0) (hf₃ : z₁ ^ 7 - 1 ≠ 0)
    (hf₄ : z₂ * z₃ ^ 3 - 1 ≠ 0) (hf₅ : z₃ ^ 7 - 1 ≠ 0) (hf₆ : z₁ * z₂ ^ 2 - 1 ≠ 0)
    (hf₇ : z₂ ^ 2 - z₃ ≠ 0) (hf₈ : z₂ ^ 7 - 1 ≠ 0) :
    example6RationalExpr z₁ z₂ z₃ =
      paramFourierDedekindCT 4 ![4, 5, 3] 7 ![z₁, z₂, z₃] := by
  have hz7 : ∀ j : Fin 3, 1 - (![z₁, z₂, z₃] : Fin 3 → ℂ) j ^ 7 ≠ 0 := by
    intro j
    fin_cases j
    · exact fun h ↦ hf₃ (by change 1 - z₁ ^ 7 = 0 at h; linear_combination -h)
    · exact fun h ↦ hf₈ (by change 1 - z₂ ^ 7 = 0 at h; linear_combination -h)
    · exact fun h ↦ hf₅ (by change 1 - z₃ ^ 7 = 0 at h; linear_combination -h)
  rw [paramCT_eq_finiteBox_div 4 ![4, 5, 3] (by omega) ![z₁, z₂, z₃] hz7, example6_box_sum_eq,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, example6RationalExpr_def]
  set f₁ : ℂ := z₁ ^ 3 - z₂
  set f₂ : ℂ := z₁ * z₃ - 1
  set f₃ : ℂ := z₁ ^ 7 - 1
  set f₄ : ℂ := z₂ * z₃ ^ 3 - 1
  set f₅ : ℂ := z₃ ^ 7 - 1
  set f₆ : ℂ := z₁ * z₂ ^ 2 - 1
  set f₇ : ℂ := z₂ ^ 2 - z₃
  set f₈ : ℂ := z₂ ^ 7 - 1
  have h13 : (1 - z₁ ^ 7) * (1 - z₂ ^ 7) * (1 - z₃ ^ 7) = -(f₃ * f₈ * f₅) := by
    simp only [f₃, f₈, f₅]; ring
  have hD_ne : f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hf₁ hf₂) hf₃) hf₄) hf₅) hf₆) hf₇) hf₈
  rw [h13]
  refine mul_right_cancel₀ hD_ne ?_
  have hclr := example6_cleared_identity z₁ z₂ z₃
  dsimp only at hclr
  have h1 : z₁ ^ 9 / (f₁ * f₂ * f₃) * (f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈) =
      z₁ ^ 9 * (f₄ * f₅ * f₆ * f₇ * f₈) := by
    have h : f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈ = (f₁ * f₂ * f₃) * (f₄ * f₅ * f₆ * f₇ * f₈) := by
      ring
    rw [h, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hf₁ hf₂) hf₃)]
  have h2 : z₃ / (f₂ * f₄ * f₅) * (f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈) =
      z₃ * (f₁ * f₃ * f₆ * f₇ * f₈) := by
    have h : f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈ = (f₂ * f₄ * f₅) * (f₁ * f₃ * f₆ * f₇ * f₈) := by
      ring
    rw [h, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hf₂ hf₄) hf₅)]
  have h3 : z₁ ^ 3 * z₂ ^ 2 / (f₂ * f₆ * f₁) * (f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈) =
      z₁ ^ 3 * z₂ ^ 2 * (f₃ * f₄ * f₅ * f₇ * f₈) := by
    have h : f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈ = (f₂ * f₆ * f₁) * (f₃ * f₄ * f₅ * f₇ * f₈) := by
      ring
    rw [h, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hf₂ hf₆) hf₁)]
  have h4 : z₂ ^ 2 * z₃ / (f₂ * f₇ * f₄) * (f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈) =
      z₂ ^ 2 * z₃ * (f₁ * f₃ * f₅ * f₆ * f₈) := by
    have h : f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈ = (f₂ * f₇ * f₄) * (f₁ * f₃ * f₅ * f₆ * f₈) := by
      ring
    rw [h, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hf₂ hf₇) hf₄)]
  have h5 : z₂ ^ 4 / (f₆ * f₇ * f₈) * (f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈) =
      z₂ ^ 4 * (f₁ * f₂ * f₃ * f₄ * f₅) := by
    have h : f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈ = (f₆ * f₇ * f₈) * (f₁ * f₂ * f₃ * f₄ * f₅) := by
      ring
    rw [h, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hf₆ hf₇) hf₈)]
  have h6 : example6BoxNum z₁ z₂ z₃ / -(f₃ * f₈ * f₅) * (f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈) =
      -(example6BoxNum z₁ z₂ z₃ * (f₁ * f₂ * f₄ * f₆ * f₇)) := by
    have h : f₁ * f₂ * f₃ * f₄ * f₅ * f₆ * f₇ * f₈ =
        -(f₃ * f₈ * f₅) * -(f₁ * f₂ * f₄ * f₆ * f₇) := by ring
    rw [h, ← mul_assoc, div_mul_cancel₀ _ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hf₃ hf₈) hf₅))]
    ring
  simp only [add_mul, sub_mul, h1, h2, h3, h4, h5, h6]
  exact hclr

end Example6Expr

/-! ### 2. Exact evaluation, multivariate punctured limit, and errata counterexamples -/

section Example6Evaluation

private def g₁ (t : ℂ) : ℂ := 1 + 3 * t + t ^ 2
private def g₂ (t : ℂ) : ℂ := 4 + 3 * t
private def g₃ (t : ℂ) : ℂ :=
  7 + 21 * t + 35 * t ^ 2 + 35 * t ^ 3 + 21 * t ^ 4 + 7 * t ^ 5 + t ^ 6
private def g₄ (t : ℂ) : ℂ := 11 + 45 * t + 81 * t ^ 2 + 54 * t ^ 3
private def g₅ (t : ℂ) : ℂ :=
  21 + 189 * t + 945 * t ^ 2 + 2835 * t ^ 3 + 5103 * t ^ 4 + 5103 * t ^ 5 + 2187 * t ^ 6
private def g₆ (t : ℂ) : ℂ := 5 + 8 * t + 4 * t ^ 2
private def g₇ (t : ℂ) : ℂ := 1 + 4 * t
private def g₈ (t : ℂ) : ℂ :=
  14 + 84 * t + 280 * t ^ 2 + 560 * t ^ 3 + 672 * t ^ 4 + 448 * t ^ 5 + 128 * t ^ 6

private def example6QuotPoly (t : ℂ) : ℂ :=
  12348 + 234612 * t + 2037420 * t ^ 2 + 11099088 * t ^ 3 + 42253092 * t ^ 4 +
    118228572 * t ^ 5 + 250009956 * t ^ 6 + 405677664 * t ^ 7 + 508116672 * t ^ 8 +
    490130424 * t ^ 9 + 360356724 * t ^ 10 + 198090144 * t ^ 11 + 78862896 * t ^ 12 +
    21500640 * t ^ 13 + 3592512 * t ^ 14 + 279936 * t ^ 15

private lemma linearPath_factors (t : ℂ) :
    ((1 + t) ^ 3 - (1 + 2 * t) = t * g₁ t) ∧
    ((1 + t) * (1 + 3 * t) - 1 = t * g₂ t) ∧
    ((1 + t) ^ 7 - 1 = t * g₃ t) ∧
    ((1 + 2 * t) * (1 + 3 * t) ^ 3 - 1 = t * g₄ t) ∧
    ((1 + 3 * t) ^ 7 - 1 = t * g₅ t) ∧
    ((1 + t) * (1 + 2 * t) ^ 2 - 1 = t * g₆ t) ∧
    ((1 + 2 * t) ^ 2 - (1 + 3 * t) = t * g₇ t) ∧
    ((1 + 2 * t) ^ 7 - 1 = t * g₈ t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈] <;> ring

private lemma example6_box_pole_cancel (t : ℂ) :
    g₃ t * g₈ t * g₅ t - 42 * example6BoxNum (1 + t) (1 + 2 * t) (1 + 3 * t) =
      t ^ 3 * example6QuotPoly t := by
  dsimp only [example6BoxNum, g₃, g₈, g₅, example6QuotPoly]
  simp only [Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private lemma example6_linearPath_eventually_ne_zero :
    ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ),
      (1 + t) ^ 3 - (1 + 2 * t) ≠ 0 ∧
      (1 + t) * (1 + 3 * t) - 1 ≠ 0 ∧
      (1 + t) ^ 7 - 1 ≠ 0 ∧
      (1 + 2 * t) * (1 + 3 * t) ^ 3 - 1 ≠ 0 ∧
      (1 + 3 * t) ^ 7 - 1 ≠ 0 ∧
      (1 + t) * (1 + 2 * t) ^ 2 - 1 ≠ 0 ∧
      (1 + 2 * t) ^ 2 - (1 + 3 * t) ≠ 0 ∧
      (1 + 2 * t) ^ 7 - 1 ≠ 0 ∧
      g₃ t * g₈ t * g₅ t ≠ 0 := by
  have hg₁ : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), g₁ t ≠ 0 :=
    (show Continuous g₁ by unfold g₁; fun_prop).continuousAt.eventually_ne (by norm_num [g₁])
  have hg₂ : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), g₂ t ≠ 0 :=
    (show Continuous g₂ by unfold g₂; fun_prop).continuousAt.eventually_ne (by norm_num [g₂])
  have hg₃ : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), g₃ t ≠ 0 :=
    (show Continuous g₃ by unfold g₃; fun_prop).continuousAt.eventually_ne (by norm_num [g₃])
  have hg₄ : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), g₄ t ≠ 0 :=
    (show Continuous g₄ by unfold g₄; fun_prop).continuousAt.eventually_ne (by norm_num [g₄])
  have hg₅ : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), g₅ t ≠ 0 :=
    (show Continuous g₅ by unfold g₅; fun_prop).continuousAt.eventually_ne (by norm_num [g₅])
  have hg₆ : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), g₆ t ≠ 0 :=
    (show Continuous g₆ by unfold g₆; fun_prop).continuousAt.eventually_ne (by norm_num [g₆])
  have hg₇ : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), g₇ t ≠ 0 :=
    (show Continuous g₇ by unfold g₇; fun_prop).continuousAt.eventually_ne (by norm_num [g₇])
  have hg₈ : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), g₈ t ≠ 0 :=
    (show Continuous g₈ by unfold g₈; fun_prop).continuousAt.eventually_ne (by norm_num [g₈])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hg₁, nhdsWithin_le_nhds hg₂,
    nhdsWithin_le_nhds hg₃, nhdsWithin_le_nhds hg₄, nhdsWithin_le_nhds hg₅,
    nhdsWithin_le_nhds hg₆, nhdsWithin_le_nhds hg₇, nhdsWithin_le_nhds hg₈] with
    t ht h1 h2 h3 h4 h5 h6 h7 h8
  have ht0 : t ≠ 0 := ht
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := linearPath_factors t
  exact ⟨by rw [e1]; exact mul_ne_zero ht0 h1,
    by rw [e2]; exact mul_ne_zero ht0 h2,
    by rw [e3]; exact mul_ne_zero ht0 h3,
    by rw [e4]; exact mul_ne_zero ht0 h4,
    by rw [e5]; exact mul_ne_zero ht0 h5,
    by rw [e6]; exact mul_ne_zero ht0 h6,
    by rw [e7]; exact mul_ne_zero ht0 h7,
    by rw [e8]; exact mul_ne_zero ht0 h8,
    mul_ne_zero (mul_ne_zero h3 h8) h5⟩

/-- Exact limit along `(1 + t, 1 + 2 t, 1 + 3 t)` with the proper factor `1 / 7`:
$$\lim_{t \to 0,\; t \ne 0} \left(
    \mathrm{example6RationalExpr}(1 + t, 1 + 2 t, 1 + 3 t) -
    \frac{1}{7 (1 - (1 + t))(1 - (1 + 2 t))(1 - (1 + 3 t))}
  \right) = \frac{1}{7}.$$ -/
theorem tendsto_example6RationalExpr_sub_seventh_linearPath :
    Tendsto (fun t : ℂ ↦
        example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / (7 * (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t))))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((1 : ℂ) / 7)) := by
  have hev : (fun t : ℂ ↦
        example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / (7 * (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)))) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun t : ℂ ↦ example6QuotPoly t / (42 * (g₃ t * g₈ t * g₅ t))) := by
    filter_upwards [self_mem_nhdsWithin, example6_linearPath_eventually_ne_zero] with t ht
      ⟨hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hf₇, hf₈, hD⟩
    have ht0 : t ≠ 0 := ht
    have hct := example6RationalExpr_eq_paramCT (1 + t) (1 + 2 * t) (1 + 3 * t)
      hf₁ hf₂ hf₃ hf₄ hf₅ hf₆ hf₇ hf₈
    have hz7 : ∀ j : Fin 3, 1 - (![1 + t, 1 + 2 * t, 1 + 3 * t] : Fin 3 → ℂ) j ^ 7 ≠ 0 := by
      intro j
      fin_cases j
      · exact fun h ↦ hf₃ (by change 1 - (1 + t) ^ 7 = 0 at h; linear_combination -h)
      · exact fun h ↦ hf₈ (by change 1 - (1 + 2 * t) ^ 7 = 0 at h; linear_combination -h)
      · exact fun h ↦ hf₅ (by change 1 - (1 + 3 * t) ^ 7 = 0 at h; linear_combination -h)
    rw [hct, paramCT_eq_finiteBox_div 4 ![4, 5, 3] (by omega) ![1 + t, 1 + 2 * t, 1 + 3 * t] hz7,
      example6_box_sum_eq, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    obtain ⟨_, _, e3, _, e5, _, _, e8⟩ := linearPath_factors t
    have h13 : (1 - (1 + t) ^ 7) * (1 - (1 + 2 * t) ^ 7) * (1 - (1 + 3 * t) ^ 7) =
        -(t ^ 3 * (g₃ t * g₈ t * g₅ t)) := by
      have h3' : 1 - (1 + t) ^ 7 = -(t * g₃ t) := by linear_combination -e3
      have h8' : 1 - (1 + 2 * t) ^ 7 = -(t * g₈ t) := by linear_combination -e8
      have h5' : 1 - (1 + 3 * t) ^ 7 = -(t * g₅ t) := by linear_combination -e5
      rw [h3', h8', h5']; ring
    have h7p : 7 * (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)) = -(42 * t ^ 3) := by
      ring
    rw [h13, h7p]
    have hcancel := example6_box_pole_cancel t
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht0
    have hden_ne : (42 : ℂ) * t ^ 3 * (g₃ t * g₈ t * g₅ t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ht3) hD
    refine mul_right_cancel₀ hden_ne ?_
    have hl1 : example6BoxNum (1 + t) (1 + 2 * t) (1 + 3 * t) / -(t ^ 3 * (g₃ t * g₈ t * g₅ t)) *
        (42 * t ^ 3 * (g₃ t * g₈ t * g₅ t)) =
        -(42 * example6BoxNum (1 + t) (1 + 2 * t) (1 + 3 * t)) := by
      have h : (42 : ℂ) * t ^ 3 * (g₃ t * g₈ t * g₅ t) =
          -(t ^ 3 * (g₃ t * g₈ t * g₅ t)) * (-42) := by ring
      rw [h, ← mul_assoc, div_mul_cancel₀ _ (neg_ne_zero.mpr (mul_ne_zero ht3 hD))]
      ring
    have hl2 : 1 / -(42 * t ^ 3) * (42 * t ^ 3 * (g₃ t * g₈ t * g₅ t)) =
        -(g₃ t * g₈ t * g₅ t) := by
      have h : (42 : ℂ) * t ^ 3 * (g₃ t * g₈ t * g₅ t) =
          -(42 * t ^ 3) * -(g₃ t * g₈ t * g₅ t) := by ring
      rw [h, ← mul_assoc,
        div_mul_cancel₀ _ (neg_ne_zero.mpr (mul_ne_zero (by norm_num) ht3)), one_mul]
    have hr1 : example6QuotPoly t / (42 * (g₃ t * g₈ t * g₅ t)) *
        (42 * t ^ 3 * (g₃ t * g₈ t * g₅ t)) = t ^ 3 * example6QuotPoly t := by
      have h : (42 : ℂ) * t ^ 3 * (g₃ t * g₈ t * g₅ t) =
          (42 * (g₃ t * g₈ t * g₅ t)) * t ^ 3 := by ring
      rw [h, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hD), mul_comm]
    rw [sub_mul, hl1, hl2, hr1]
    linear_combination hcancel
  have hcont : ContinuousAt (fun t : ℂ ↦ example6QuotPoly t / (42 * (g₃ t * g₈ t * g₅ t))) 0 := by
    have hnum : Continuous example6QuotPoly := by unfold example6QuotPoly; fun_prop
    have hden : Continuous (fun t : ℂ ↦ 42 * (g₃ t * g₈ t * g₅ t)) := by
      unfold g₃ g₈ g₅; fun_prop
    exact hnum.continuousAt.div hden.continuousAt (by norm_num [g₃, g₈, g₅])
  have hval : example6QuotPoly 0 / (42 * (g₃ 0 * g₈ 0 * g₅ 0)) = (1 : ℂ) / 7 := by
    norm_num [example6QuotPoly, g₃, g₈, g₅]
  rw [← hval]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Exact evaluation of the Fourier–Dedekind sum $s_4(4, 3, 5; 7) = 1 / 7$. -/
theorem fourierDedekindSum_example6 :
    fourierDedekindSum 4 ![4, 3, 5] 7 = (1 : ℂ) / 7 := by
  have hcop : ∀ j : Fin 3, Nat.Coprime ((![4, 5, 3] : Fin 3 → ℕ) j) 7 := by
    intro j; fin_cases j <;> decide
  have hc : ∀ j : Fin 3, (![1, 2, 3] : Fin 3 → ℂ) j ≠ 0 := by
    intro j; fin_cases j <;> norm_num
  have hlim₁ := tendsto_paramCT_linearPath_eq_fourierDedekindSum 4 ![4, 5, 3] (by omega) hcop
    ![1, 2, 3] hc
  have hev : (fun t : ℂ ↦
        paramFourierDedekindCT 4 ![4, 5, 3] 7 (fun j ↦ 1 + (![1, 2, 3] : Fin 3 → ℂ) j * t) -
          1 / ((7 : ℂ) * ∏ j : Fin 3, (1 - (1 + (![1, 2, 3] : Fin 3 → ℂ) j * t)))) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun t : ℂ ↦
        example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / (7 * (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)))) := by
    filter_upwards [example6_linearPath_eventually_ne_zero] with t
      ⟨hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hf₇, hf₈, _⟩
    have hvec : (fun j : Fin 3 ↦ 1 + (![1, 2, 3] : Fin 3 → ℂ) j * t) =
        ![1 + t, 1 + 2 * t, 1 + 3 * t] := by
      ext j; fin_cases j <;> simp
    rw [hvec, ← example6RationalExpr_eq_paramCT (1 + t) (1 + 2 * t) (1 + 3 * t)
      hf₁ hf₂ hf₃ hf₄ hf₅ hf₆ hf₇ hf₈, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hlim₂ : Tendsto (fun t : ℂ ↦
        example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / (7 * (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t))))
      (𝓝[≠] (0 : ℂ)) (𝓝 (fourierDedekindSum 4 ![4, 5, 3] 7)) :=
    hlim₁.congr' hev
  have h453 : fourierDedekindSum 4 ![4, 5, 3] 7 = (1 : ℂ) / 7 :=
    tendsto_nhds_unique hlim₂ tendsto_example6RationalExpr_sub_seventh_linearPath
  have hperm : (![4, 3, 5] : Fin 3 → ℕ) = (![4, 5, 3] : Fin 3 → ℕ) ∘ Equiv.swap 1 2 := by
    ext j; fin_cases j <;> decide
  rw [hperm, fourierDedekindSum_perm, h453]

/-- Negative-index companion evaluation $s_{-3}(4, 3, 5; 7) = 1 / 7$, exercising
`fourierDedekindSum` on negative integer indices $n \in \mathbb{Z}$. -/
theorem fourierDedekindSum_example6_neg :
    fourierDedekindSum (-3) ![4, 3, 5] 7 = (1 : ℂ) / 7 := by
  rw [← fourierDedekindSum_mod (-3) ![4, 3, 5] (by omega : (7 : ℕ) ≠ 0)]
  have hmod : (-3 : ℤ) % ((7 : ℕ) : ℤ) = 4 := by decide
  rw [hmod, fourierDedekindSum_example6]

/-- The Zariski-open domain in $\mathbb{C}^3$ away from $z_j = 1$ and the eight denominator
hypersurfaces of `example6RationalExpr`. -/
def example6ValidSet : Set (Fin 3 → ℂ) :=
  {z | (∀ j : Fin 3, z j ≠ 1) ∧
    (z 0) ^ 3 - z 1 ≠ 0 ∧ z 0 * z 2 - 1 ≠ 0 ∧ (z 0) ^ 7 - 1 ≠ 0 ∧
    z 1 * (z 2) ^ 3 - 1 ≠ 0 ∧ (z 2) ^ 7 - 1 ≠ 0 ∧ z 0 * (z 1) ^ 2 - 1 ≠ 0 ∧
    (z 1) ^ 2 - z 2 ≠ 0 ∧ (z 1) ^ 7 - 1 ≠ 0}

/-- `example6ValidSet` meets every neighborhood of `(1, 1, 1) ∈ ℂ³` (witnessed by the linear path
`t ↦ ![1 + t, 1 + 2 * t, 1 + 3 * t]`), so `𝓝[example6ValidSet] (fun _ ↦ 1)` is nontrivial. -/
theorem example6ValidSet_nhdsWithin_neBot :
    (𝓝[example6ValidSet] (fun _ : Fin 3 ↦ (1 : ℂ))).NeBot := by
  have hpath : Tendsto (fun t : ℂ ↦ (![1 + t, 1 + 2 * t, 1 + 3 * t] : Fin 3 → ℂ))
      (𝓝[≠] (0 : ℂ)) (𝓝[example6ValidSet] (fun _ : Fin 3 ↦ (1 : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℂ ↦ (![1 + t, 1 + 2 * t, 1 + 3 * t] : Fin 3 → ℂ)) := by
        refine continuous_pi fun j ↦ ?_
        fin_cases j
        · change Continuous fun t : ℂ ↦ 1 + t; fun_prop
        · change Continuous fun t : ℂ ↦ 1 + 2 * t; fun_prop
        · change Continuous fun t : ℂ ↦ 1 + 3 * t; fun_prop
      have h0 : (![1 + (0 : ℂ), 1 + 2 * (0 : ℂ), 1 + 3 * (0 : ℂ)] : Fin 3 → ℂ) =
          fun _ ↦ (1 : ℂ) := by
        ext j; fin_cases j <;> norm_num
      have htend := (hcont.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
      rwa [h0] at htend
    · filter_upwards [self_mem_nhdsWithin, example6_linearPath_eventually_ne_zero] with t ht
        ⟨hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hf₇, hf₈, _⟩
      have ht0 : t ≠ 0 := ht
      refine ⟨fun j ↦ ?_, ?_⟩
      · fin_cases j <;> simp [ht0]
      · simpa using ⟨hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hf₇, hf₈⟩
  exact hpath.neBot

/-- Full three-variable punctured-neighborhood limit in $\mathbb{C}^3$ on `example6ValidSet`:
$$\lim_{\substack{z \to (1, 1, 1) \\ z \in \mathrm{example6ValidSet}}}
  \left(\mathrm{example6RationalExpr}(z_1, z_2, z_3) -
    \frac{1}{7 (1 - z_1)(1 - z_2)(1 - z_3)}\right) = \frac{1}{7}.$$ -/
theorem tendsto_example6RationalExpr_sub_seventh_nhdsWithin :
    Tendsto (fun z : Fin 3 → ℂ ↦
        example6RationalExpr (z 0) (z 1) (z 2) -
          1 / (7 * (1 - z 0) * (1 - z 1) * (1 - z 2)))
      (𝓝[example6ValidSet] (fun _ : Fin 3 ↦ (1 : ℂ)))
      (𝓝 ((1 : ℂ) / 7)) := by
  have hcop : ∀ j : Fin 3, Nat.Coprime ((![4, 5, 3] : Fin 3 → ℕ) j) 7 := by
    intro j; fin_cases j <;> decide
  have hperm : (![4, 5, 3] : Fin 3 → ℕ) = (![4, 3, 5] : Fin 3 → ℕ) ∘ Equiv.swap 1 2 := by
    ext j; fin_cases j <;> decide
  have h453 : fourierDedekindSum 4 ![4, 5, 3] 7 = (1 : ℂ) / 7 := by
    rw [hperm, fourierDedekindSum_perm, fourierDedekindSum_example6]
  have hsub : example6ValidSet ⊆ {z : Fin 3 → ℂ | ∀ j : Fin 3, z j ≠ 1} := fun _ hz ↦ hz.1
  have hbase := (tendsto_paramFourierDedekindCT_sub_eq_fourierDedekindSum 4 ![4, 5, 3] (by omega)
    hcop).mono_left (nhdsWithin_mono _ hsub)
  rw [h453] at hbase
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z ⟨_, hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hf₇, hf₈⟩
  have hvec : ![z 0, z 1, z 2] = z := by ext j; fin_cases j <;> rfl
  rw [example6RationalExpr_eq_paramCT (z 0) (z 1) (z 2) hf₁ hf₂ hf₃ hf₄ hf₅ hf₆ hf₇ hf₈, hvec,
    Fin.prod_univ_three]
  ring

/-- Counterexample for the missing factor `1 / b = 1 / 7` in lines 313 and 325 of Example 6: along
the generic line `z = (1 + t, 1 + 2 t, 1 + 3 t)` (`t ≠ 0`), the unscaled difference
`example6RationalExpr (1 + t) (1 + 2 t) (1 + 3 t) - 1 / ((1 - z₁)(1 - z₂)(1 - z₃))` has a triple
pole `1 / (7 t³)` as `t → 0` and does not tend to any finite complex limit `L`. -/
theorem example6_unscaled_not_tendsto (L : ℂ) :
    ¬ Tendsto (fun t : ℂ ↦
        example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / ((1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t))))
      (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
  intro hL
  have hdiff : Tendsto (fun t : ℂ ↦
        (example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / ((1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)))) -
        (example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / (7 * (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)))))
      (𝓝[≠] (0 : ℂ)) (𝓝 (L - (1 : ℂ) / 7)) :=
    hL.sub tendsto_example6RationalExpr_sub_seventh_linearPath
  have hmul : Tendsto (fun t : ℂ ↦
        t ^ 3 * ((example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / ((1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)))) -
        (example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / (7 * (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t))))))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((0 : ℂ) ^ 3 * (L - (1 : ℂ) / 7))) :=
    ((continuous_pow 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hdiff
  have hev : (fun t : ℂ ↦
        t ^ 3 * ((example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / ((1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)))) -
        (example6RationalExpr (1 + t) (1 + 2 * t) (1 + 3 * t) -
          1 / (7 * (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)))))) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun _ ↦ (1 : ℂ) / 7 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have h1 : (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)) = -(6 * t ^ 3) := by ring
    have h2 : 7 * (1 - (1 + t)) * (1 - (1 + 2 * t)) * (1 - (1 + 3 * t)) = -(42 * t ^ 3) := by ring
    rw [h1, h2]
    field_simp [ht0]
    ring
  have heq : (0 : ℂ) ^ 3 * (L - (1 : ℂ) / 7) = (1 : ℂ) / 7 :=
    tendsto_nhds_unique (hmul.congr' hev) tendsto_const_nhds
  norm_num at heq

/-- Direct multivariate counterexample on `paramFourierDedekindCT 4 ![4, 3, 5] 7` (`Q_z`): omitting
the factor `1 / 7` in `Q_z - 1 / ((1 - z₁)(1 - z₂)(1 - z₃))` prevents convergence to any finite
limit `L : ℂ` as `z → (1, 1, 1)` with `z_j ≠ 1`. -/
theorem paramCT_example6_unscaled_not_tendsto (L : ℂ) :
    ¬ Tendsto (fun z : Fin 3 → ℂ ↦
        paramFourierDedekindCT 4 ![4, 3, 5] 7 z - 1 / ∏ j : Fin 3, (1 - z j))
      (𝓝[{z : Fin 3 → ℂ | ∀ j : Fin 3, z j ≠ 1}] (fun _ ↦ (1 : ℂ)))
      (𝓝 L) := by
  intro hL
  have hcop : ∀ j : Fin 3, Nat.Coprime ((![4, 3, 5] : Fin 3 → ℕ) j) 7 := by
    intro j; fin_cases j <;> decide
  have hscaled := tendsto_paramFourierDedekindCT_sub_eq_fourierDedekindSum 4 ![4, 3, 5] (by omega)
    hcop
  have hpath : Tendsto (fun t : ℂ ↦ (fun _ : Fin 3 ↦ 1 - t)) (𝓝[≠] (0 : ℂ))
      (𝓝[{z : Fin 3 → ℂ | ∀ j : Fin 3, z j ≠ 1}] (fun _ ↦ (1 : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℂ ↦ (fun _ : Fin 3 ↦ 1 - t)) 0 :=
        continuousAt_pi.mpr fun _ ↦ continuousAt_const.sub continuousAt_id
      have h0 : (fun _ : Fin 3 ↦ (1 : ℂ) - 0) = fun _ ↦ (1 : ℂ) := by ext; norm_num
      have htend := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
      rwa [h0] at htend
    · filter_upwards [self_mem_nhdsWithin] with t ht _ h1
      have ht0 : t ≠ 0 := ht
      exact ht0 (by linear_combination -h1)
  have hdiff := (hL.sub hscaled).comp hpath
  have hmul := ((continuous_pow 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hdiff
  have hev : (fun t : ℂ ↦
        t ^ 3 * (((paramFourierDedekindCT 4 ![4, 3, 5] 7 (fun _ ↦ 1 - t) -
            1 / ∏ j : Fin 3, (1 - (1 - t))) -
          (paramFourierDedekindCT 4 ![4, 3, 5] 7 (fun _ ↦ 1 - t) -
            1 / ((7 : ℂ) * ∏ j : Fin 3, (1 - (1 - t))))))) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun _ ↦ -((6 : ℂ) / 7) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [Fin.prod_univ_three]
    have hp : (1 - (1 - t)) * (1 - (1 - t)) * (1 - (1 - t)) = t ^ 3 := by ring
    rw [hp]
    field_simp [ht0]
    ring
  have heq : (0 : ℂ) ^ 3 * (L - fourierDedekindSum 4 ![4, 3, 5] 7) = -((6 : ℂ) / 7) :=
    tendsto_nhds_unique (hmul.congr' hev) tendsto_const_nhds
  norm_num at heq

end Example6Evaluation

/-! ### 3. Appendix benchmark evaluation: `s_{111}(2, 3; 5) = -1 / 5` -/

section Maple1Benchmark

private def maple1BoxNum (z : ℂ) : ℂ :=
  ∑ r₁ : Fin 5, ∑ r₂ : Fin 5,
    if 5 ∣ 1 + 2 * (r₁ : ℕ) + 3 * (r₂ : ℕ) then z ^ ((r₁ : ℕ) + (r₂ : ℕ)) else 0

private def h5Poly (t : ℂ) : ℂ := 5 + 10 * t + 10 * t ^ 2 + 5 * t ^ 3 + t ^ 4

private def maple1QuotPoly (t : ℂ) : ℂ :=
  -25 - 75 * t - 105 * t ^ 2 - 85 * t ^ 3 - 40 * t ^ 4 - 10 * t ^ 5 - t ^ 6

private lemma maple1_pole_cancel (t : ℂ) :
    5 * maple1BoxNum (1 + t) - h5Poly t * h5Poly t = t ^ 2 * maple1QuotPoly t := by
  dsimp only [maple1BoxNum, h5Poly, maple1QuotPoly]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Exact evaluation of the Appendix Maple benchmark $s_{111}(2, 3; 5) = -1 / 5$. -/
theorem fourierDedekindSum_maple1_example :
    fourierDedekindSum 111 ![2, 3] 5 = -((1 : ℂ) / 5) := by
  rw [← fourierDedekindSum_mod 111 ![2, 3] (by omega : (5 : ℕ) ≠ 0)]
  have hmod : (111 : ℤ) % ((5 : ℕ) : ℤ) = 1 := by decide
  rw [hmod]
  have hcop : ∀ j : Fin 2, Nat.Coprime ((![2, 3] : Fin 2 → ℕ) j) 5 := by
    intro j; fin_cases j <;> decide
  have hc : ∀ j : Fin 2, (![1, 1] : Fin 2 → ℂ) j ≠ 0 := by
    intro j; fin_cases j <;> norm_num
  have hlim₁ := tendsto_paramCT_linearPath_eq_fourierDedekindSum 1 ![2, 3] (by omega) hcop
    ![1, 1] hc
  have hh5_ne : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), h5Poly t ≠ 0 :=
    (show Continuous h5Poly by unfold h5Poly; fun_prop).continuousAt.eventually_ne
      (by norm_num [h5Poly])
  have hev : (fun t : ℂ ↦
        paramFourierDedekindCT 1 ![2, 3] 5 (fun j ↦ 1 + (![1, 1] : Fin 2 → ℂ) j * t) -
          1 / ((5 : ℂ) * ∏ j : Fin 2, (1 - (1 + (![1, 1] : Fin 2 → ℂ) j * t)))) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun t : ℂ ↦ maple1QuotPoly t / (5 * (h5Poly t * h5Poly t))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hh5_ne] with t ht hh5
    have ht0 : t ≠ 0 := ht
    have h1sub : 1 - (1 + t) ^ 5 = -(t * h5Poly t) := by dsimp only [h5Poly]; ring
    have h1sub_ne : 1 - (1 + t) ^ 5 ≠ 0 := by
      rw [h1sub]; exact neg_ne_zero.mpr (mul_ne_zero ht0 hh5)
    have hvec : (fun j : Fin 2 ↦ 1 + (![1, 1] : Fin 2 → ℂ) j * t) = ![1 + t, 1 + t] := by
      ext j; fin_cases j <;> simp
    rw [hvec]
    have hz5 : ∀ j : Fin 2, 1 - (![1 + t, 1 + t] : Fin 2 → ℂ) j ^ 5 ≠ 0 := by
      intro j; fin_cases j <;> simpa using h1sub_ne
    rw [paramCT_eq_finiteBox_div 1 ![2, 3] (by omega) ![1 + t, 1 + t] hz5, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hbox : (∑ r : Fin 2 → Fin 5,
          if ((5 : ℕ) : ℤ) ∣ (1 : ℤ) + ∑ j : Fin 2, ((![2, 3] : Fin 2 → ℕ) j : ℤ) * (r j : ℕ) then
            ∏ j : Fin 2, (![1 + t, 1 + t] : Fin 2 → ℂ) j ^ (r j : ℕ)
          else 0) = maple1BoxNum (1 + t) := by
      let e : (Fin 2 → Fin 5) ≃ Fin 5 × Fin 5 :=
        { toFun := fun r ↦ (r 0, r 1)
          invFun := fun p ↦ ![p.1, p.2]
          left_inv := fun r ↦ funext fun i ↦ by fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [← Equiv.sum_comp e.symm]
      simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, maple1BoxNum, Fin.sum_univ_two,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
      have hcast : ((1 : ℤ) + (((2 : ℕ) : ℤ) * (r₁ : ℕ) + ((3 : ℕ) : ℤ) * (r₂ : ℕ))) =
          ((1 + 2 * (r₁ : ℕ) + 3 * (r₂ : ℕ) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcast]
      simp only [Int.ofNat_dvd]
      split_ifs <;> simp [pow_add]
    rw [hbox, h1sub]
    have h5p : (5 : ℂ) * ((1 - (1 + 1 * t)) * (1 - (1 + 1 * t))) = 5 * t ^ 2 := by ring
    rw [show (5 : ℂ) * ∏ j : Fin 2, (1 - (1 + (![1, 1] : Fin 2 → ℂ) j * t)) = 5 * t ^ 2 by
      rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact h5p]
    have hcancel := maple1_pole_cancel t
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    have hh52 : h5Poly t * h5Poly t ≠ 0 := mul_ne_zero hh5 hh5
    field_simp [ht2, hh52]
    linear_combination hcancel
  have hcont : ContinuousAt (fun t : ℂ ↦ maple1QuotPoly t / (5 * (h5Poly t * h5Poly t))) 0 := by
    have hnum : Continuous maple1QuotPoly := by unfold maple1QuotPoly; fun_prop
    have hden : Continuous (fun t : ℂ ↦ 5 * (h5Poly t * h5Poly t)) := by unfold h5Poly; fun_prop
    exact hnum.continuousAt.div hden.continuousAt (by norm_num [h5Poly])
  have hval : maple1QuotPoly 0 / (5 * (h5Poly 0 * h5Poly 0)) = -((1 : ℂ) / 5) := by
    norm_num [maple1QuotPoly, h5Poly]
  rw [← hval]
  exact tendsto_nhds_unique (hlim₁.congr' hev) (hcont.tendsto.mono_left nhdsWithin_le_nhds)

end Maple1Benchmark

end Papers.arxiv_2303_01185
