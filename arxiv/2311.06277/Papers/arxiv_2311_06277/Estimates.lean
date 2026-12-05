module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović and Nikola Tuneski, "On a special class of Schwartz functions", arXiv:2311.06277v1
(submitted 2023-10-26), https://arxiv.org/abs/2311.06277v1. Original paper copyright (c) 2023
Milutin Obradović and Nikola Tuneski, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4 (with standard errata repairs); no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_06277.Carlson

/-!
# Coefficient Combination Estimates for the Class $\mathcal{B}'_0$

This module formalizes Section 2 (excluding the class $\mathcal{U}$ application) of
Milutin Obradović and Nikola Tuneski, *On a special class of Schwartz functions*
(`arXiv:2311.06277`), establishing sharp and piecewise-sharp bounds on the nonlinear Taylor
coefficient functionals $|c_3 - c_1 c_2|$, $|c_3 - \mu c_1 c_2|$, $|c_1 c_3 - c_2^2|$,
$|c_1 c_3 - \mu c_2^2|$, and $|c_4 - c_2^2|$ for functions in $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`), along with a direct proof from Carlson's inequalities of the
Schwarz-class ($\mathcal{B}_0$) bound $|c_3 - c_1 c_2| \le 1$ and explicit extremal sharpness
witnesses.

## Main declarations

- `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_const_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_two_mul_le`: piecewise
  bounds for `‖c₃ - μ * c₁ * c₂‖` and their specializations at `μ = 1` and `μ = 2`.
- `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalCube`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_schwarzExtremalTwoDeriv`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_two_mul_schwarzExtremalTwoDeriv`:
  sharpness witnesses via `Papers.arxiv_2311_06277.schwarzExtremalCube` and
  `Papers.arxiv_2311_06277.schwarzExtremalTwoDeriv`.
- `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_le_one_third`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_three_sub_mul_le_one`,
  `Papers.arxiv_2311_06277.isSchwarzMap_z_cube`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_z_cube`: global bounds
  `‖c₃ - c₁ * c₂‖ ≤ 1 / 3` on $\mathcal{B}'_0$ and `‖c₃ - c₁ * c₂‖ ≤ 1` on $\mathcal{B}_0$ with
  sharpness witness `z ↦ z ^ 3`.
- `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_one_mul_three_sub_sq_schwarzExtremalTwoDeriv`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le_poly`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le_quarter`:
  sharp bound on `‖c₁ * c₃ - c₂ ^ 2‖` and its global maximum `1 / 4`.
- `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_mul_sq_le`:
  piecewise bound on `‖c₁ * c₃ - μ * c₂ ^ 2‖`.
- `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_four_sub_sq_le`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_four_sub_sq_schwarzExtremalThreeDeriv`: sharp bound
  on `‖c₄ - c₂ ^ 2‖` via `Papers.arxiv_2311_06277.schwarzExtremalThreeDeriv`.

## Source correspondence

In `main.tex` (`lines 230–398`):

- Theorem 1 (`lines 234–263`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_le`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_schwarzExtremalCube`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_schwarzExtremalTwoDeriv`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_schwarzExtremalTwoDeriv_eq_bound`.
- Remark 1 (`lines 267–273`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_le_one_third`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_three_sub_mul_le_one`,
  `Papers.arxiv_2311_06277.isSchwarzMap_z_cube`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_z_cube`.
- Theorem 2 (`lines 279–291`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_const_le`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalCube`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_schwarzExtremalTwoDeriv_one`,
  `norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv_eq_bound`.
- Corollary 1 (`lines 298–310`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_two_mul_le`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_two_mul_schwarzExtremalCube`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_two_mul_schwarzExtremalTwoDeriv`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_three_sub_two_mul_schwarzExtremalTwoDeriv_eq_bound`.
- Theorem 3 (`lines 318–338`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_one_mul_three_sub_sq_schwarzExtremalTwoDeriv`.
- Remark 2 (`lines 342–345`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le_poly`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le_quarter`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_one_mul_three_sub_sq_schwarzExtremalTwoDeriv_zero`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_one_mul_three_sub_sq_half_sq`.
- Theorem 4 (`lines 365–376`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_mul_sq_le`.
- Theorem 5 (`lines 384–397`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_four_sub_sq_le`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_four_sub_sq_schwarzExtremalThreeDeriv`,
  `Papers.arxiv_2311_06277.norm_taylorCoeffZero_schwarzExtremalThreeDeriv_one`.
-/

public section

open Complex

namespace Papers.arxiv_2311_06277

/-! ### Bounds on $|c_3 - \mu c_1 c_2|$ and $|c_3 - c_1 c_2|$ -/

section ThreeSubMul

private lemma quadratic_coeff_bound {m x y : ℝ} (hm : 0 ≤ m) (hx0 : 0 ≤ x)
    (hyb : y ≤ (1 - x ^ 2) / 2) :
    -(4 / (3 * (1 + x))) * y ^ 2 + m * x * y + (1 / 3 : ℝ) * (1 - x ^ 2) ≤
      if x ≤ (1 + (3 / 4 : ℝ) * m)⁻¹ then
        (1 / 48 : ℝ) * (1 + x) * (9 * m ^ 2 * x ^ 2 - 16 * x + 16)
      else (1 / 3 + 1 / 2 * m) * x * (1 - x ^ 2) := by
  have hx_pos : 0 < 1 + x := by linarith
  have hm_pos : 0 < 1 + (3 / 4 : ℝ) * m := by linarith
  split_ifs with hcase
  · have hid : (1 / 48 : ℝ) * (1 + x) * (9 * m ^ 2 * x ^ 2 - 16 * x + 16) -
        (-(4 / (3 * (1 + x))) * y ^ 2 + m * x * y + (1 / 3 : ℝ) * (1 - x ^ 2)) =
        (4 / (3 * (1 + x))) * (y - (3 / 8 : ℝ) * m * x * (1 + x)) ^ 2 := by
      field_simp [hx_pos.ne']
      ring
    have hsq : 0 ≤ (4 / (3 * (1 + x))) * (y - (3 / 8 : ℝ) * m * x * (1 + x)) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  · rw [inv_eq_one_div, le_div_iff₀ hm_pos, not_le] at hcase
    let b : ℝ := (1 - x ^ 2) / 2
    have hb_val : -(4 / (3 * (1 + x))) * b ^ 2 + m * x * b + (1 / 3 : ℝ) * (1 - x ^ 2) =
        (1 / 3 + 1 / 2 * m) * x * (1 - x ^ 2) := by
      dsimp only [b]
      field_simp [hx_pos.ne']
      ring
    have hdiff : (-(4 / (3 * (1 + x))) * b ^ 2 + m * x * b + (1 / 3 : ℝ) * (1 - x ^ 2)) -
        (-(4 / (3 * (1 + x))) * y ^ 2 + m * x * y + (1 / 3 : ℝ) * (1 - x ^ 2)) =
        (b - y) * (m * x - (4 / (3 * (1 + x))) * (b + y)) := by
      ring
    have hby : 0 ≤ b - y := sub_nonneg.mpr hyb
    have hsum_le : b + y ≤ 1 - x ^ 2 := by dsimp only [b] at *; linarith
    have hdiv_le : (4 / (3 * (1 + x))) * (b + y) ≤ (4 / 3 : ℝ) * (1 - x) := by
      calc (4 / (3 * (1 + x))) * (b + y)
          ≤ (4 / (3 * (1 + x))) * (1 - x ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (4 / 3 : ℝ) * (1 - x) := by
            field_simp [hx_pos.ne']
            ring
    have hmx : (4 / 3 : ℝ) * (1 - x) < m * x := by linarith
    have hfac : 0 ≤ m * x - (4 / (3 * (1 + x))) * (b + y) := by linarith
    linarith [mul_nonneg hby hfac]

private lemma schwarzExtremalTwoDeriv_three_sub_mul_const {a : ℝ} (ha : |a| ≤ 1) (μ : ℂ) :
    taylorCoeffZero (schwarzExtremalTwoDeriv a) 3 -
        μ * taylorCoeffZero (schwarzExtremalTwoDeriv a) 1 *
          taylorCoeffZero (schwarzExtremalTwoDeriv a) 2 =
      -((1 / 3 : ℂ) + (1 / 2 : ℂ) * μ) * (a : ℂ) * (1 - (a : ℂ) ^ 2) := by
  rw [taylorCoeffZero_schwarzExtremalTwoDeriv_three ha,
    taylorCoeffZero_schwarzExtremalTwoDeriv_one ha,
    taylorCoeffZero_schwarzExtremalTwoDeriv_two ha]
  ring

/-- Piecewise upper bound for `‖c₃ - μ * c₁ * c₂‖` on the class $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`) for arbitrary `μ : ℂ`. -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_const_le {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) (μ : ℂ) :
    ‖taylorCoeffZero ω 3 - μ * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ ≤
      if ‖taylorCoeffZero ω 1‖ ≤ (1 + (3 / 4 : ℝ) * ‖μ‖)⁻¹ then
        (1 / 48 : ℝ) * (1 + ‖taylorCoeffZero ω 1‖) *
          (9 * ‖μ‖ ^ 2 * ‖taylorCoeffZero ω 1‖ ^ 2 - 16 * ‖taylorCoeffZero ω 1‖ + 16)
      else (1 / 3 + 1 / 2 * ‖μ‖) * ‖taylorCoeffZero ω 1‖ * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
  have hx0 : 0 ≤ ‖taylorCoeffZero ω 1‖ := norm_nonneg _
  have hx_pos : 0 < 1 + ‖taylorCoeffZero ω 1‖ := by linarith
  have htri : ‖taylorCoeffZero ω 3 - μ * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ ≤
      ‖taylorCoeffZero ω 3‖ + ‖μ‖ * ‖taylorCoeffZero ω 1‖ * ‖taylorCoeffZero ω 2‖ := by
    calc ‖taylorCoeffZero ω 3 - μ * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖
        ≤ ‖taylorCoeffZero ω 3‖ + ‖μ * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ :=
          norm_sub_le _ _
      _ = ‖taylorCoeffZero ω 3‖ + ‖μ‖ * ‖taylorCoeffZero ω 1‖ * ‖taylorCoeffZero ω 2‖ := by
          rw [norm_mul, norm_mul]
  have h3 := hω.norm_taylorCoeffZero_three_le
  have hsum : ‖taylorCoeffZero ω 3‖ + ‖μ‖ * ‖taylorCoeffZero ω 1‖ * ‖taylorCoeffZero ω 2‖ ≤
      -(4 / (3 * (1 + ‖taylorCoeffZero ω 1‖))) * ‖taylorCoeffZero ω 2‖ ^ 2 +
        ‖μ‖ * ‖taylorCoeffZero ω 1‖ * ‖taylorCoeffZero ω 2‖ +
        (1 / 3 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
    have heq : (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
          4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) / 3 +
          ‖μ‖ * ‖taylorCoeffZero ω 1‖ * ‖taylorCoeffZero ω 2‖ =
        -(4 / (3 * (1 + ‖taylorCoeffZero ω 1‖))) * ‖taylorCoeffZero ω 2‖ ^ 2 +
          ‖μ‖ * ‖taylorCoeffZero ω 1‖ * ‖taylorCoeffZero ω 2‖ +
          (1 / 3 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
      field_simp [hx_pos.ne']
      ring
    linarith [h3, heq]
  exact htri.trans (hsum.trans (quadratic_coeff_bound (norm_nonneg μ) hx0
    hω.norm_taylorCoeffZero_two_le))

/-- Piecewise upper bound for `‖c₃ - c₁ * c₂‖` on the class $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`). -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_le {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 3 - taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ ≤
      if ‖taylorCoeffZero ω 1‖ ≤ 4 / 7 then
        (1 / 48 : ℝ) * (1 + ‖taylorCoeffZero ω 1‖) *
          (9 * ‖taylorCoeffZero ω 1‖ ^ 2 - 16 * ‖taylorCoeffZero ω 1‖ + 16)
      else (5 / 6 : ℝ) * ‖taylorCoeffZero ω 1‖ * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
  have h := hω.norm_taylorCoeffZero_three_sub_mul_const_le 1
  have h7 : (1 + (3 / 4 : ℝ))⁻¹ = 4 / 7 := by norm_num
  rw [one_mul, norm_one, mul_one, one_pow, h7] at h
  refine h.trans_eq ?_
  split_ifs <;> ring

/-- Piecewise upper bound for `‖c₃ - 2 * c₁ * c₂‖` on the class $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`). -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_two_mul_le {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 3 - 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ ≤
      if ‖taylorCoeffZero ω 1‖ ≤ 2 / 5 then
        (1 / 12 : ℝ) * (1 + ‖taylorCoeffZero ω 1‖) *
          (9 * ‖taylorCoeffZero ω 1‖ ^ 2 - 4 * ‖taylorCoeffZero ω 1‖ + 4)
      else (4 / 3 : ℝ) * ‖taylorCoeffZero ω 1‖ * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
  have h := hω.norm_taylorCoeffZero_three_sub_mul_const_le 2
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h25 : (1 + (3 / 4 : ℝ) * 2)⁻¹ = 2 / 5 := by norm_num
  rw [hnorm2, h25] at h
  refine h.trans_eq ?_
  split_ifs <;> ring

/-- Sharpness at `c₁ = 0` for the bound on `‖c₃ - μ * c₁ * c₂‖` via
`Complex.schwarzExtremalCube`. -/
theorem norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalCube (μ : ℂ) :
    ‖taylorCoeffZero schwarzExtremalCube 3 -
        μ * taylorCoeffZero schwarzExtremalCube 1 * taylorCoeffZero schwarzExtremalCube 2‖ =
      1 / 3 := by
  rw [taylorCoeffZero_schwarzExtremalCube_three, taylorCoeffZero_schwarzExtremalCube_one,
    taylorCoeffZero_schwarzExtremalCube_two]
  norm_num

/-- Sharpness at `c₁ = 0` for the bound on `‖c₃ - c₁ * c₂‖` via
`Complex.schwarzExtremalCube`. -/
theorem norm_taylorCoeffZero_three_sub_mul_schwarzExtremalCube :
    ‖taylorCoeffZero schwarzExtremalCube 3 -
        taylorCoeffZero schwarzExtremalCube 1 * taylorCoeffZero schwarzExtremalCube 2‖ = 1 / 3 := by
  simpa using norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalCube 1

/-- Sharpness at `c₁ = 0` for the bound on `‖c₃ - 2 * c₁ * c₂‖` via
`Complex.schwarzExtremalCube`. -/
theorem norm_taylorCoeffZero_three_sub_two_mul_schwarzExtremalCube :
    ‖taylorCoeffZero schwarzExtremalCube 3 -
        2 * taylorCoeffZero schwarzExtremalCube 1 * taylorCoeffZero schwarzExtremalCube 2‖ =
      1 / 3 :=
  norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalCube 2

/-- First Taylor coefficient modulus of `Complex.schwarzExtremalTwoDeriv a` for `0 ≤ a ≤ 1`. -/
theorem norm_taylorCoeffZero_schwarzExtremalTwoDeriv_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ = a := by
  have ha : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  rw [taylorCoeffZero_schwarzExtremalTwoDeriv_one ha, Complex.norm_real, Real.norm_of_nonneg ha0]

/-- Exact modulus `‖c₃ - μ * c₁ * c₂‖` for `Complex.schwarzExtremalTwoDeriv a` with `0 ≤ a ≤ 1`
and nonnegative real `μ`. -/
theorem norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) {μ : ℂ} (hμ_im : μ.im = 0) (hμ_re : 0 ≤ μ.re) :
    ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 3 -
        μ * taylorCoeffZero (schwarzExtremalTwoDeriv a) 1 *
          taylorCoeffZero (schwarzExtremalTwoDeriv a) 2‖ =
      (1 / 3 + 1 / 2 * ‖μ‖) * a * (1 - a ^ 2) := by
  have ha : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  let m : ℝ := μ.re
  have hμ_eq : μ = (m : ℂ) := Complex.ext (by simp [m]) (by simp [hμ_im])
  have hnorm_μ : ‖μ‖ = m := by
    rw [hμ_eq, Complex.norm_real, Real.norm_of_nonneg hμ_re]
  have hval : -((1 / 3 : ℂ) + (1 / 2 : ℂ) * μ) * (a : ℂ) * (1 - (a : ℂ) ^ 2) =
      ((-((1 / 3 + 1 / 2 * m) * a * (1 - a ^ 2)) : ℝ) : ℂ) := by
    rw [hμ_eq]
    push_cast
    ring
  have hnonneg : 0 ≤ (1 / 3 + 1 / 2 * m) * a * (1 - a ^ 2) := by
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have hm : 0 ≤ 1 / 3 + 1 / 2 * m := by dsimp only [m]; linarith
    exact mul_nonneg (mul_nonneg hm ha0) ha2
  rw [schwarzExtremalTwoDeriv_three_sub_mul_const ha μ, hval, hnorm_μ, Complex.norm_real,
    norm_neg, Real.norm_of_nonneg hnonneg]

/-- Exact piecewise-bound sharpness on `(1 + (3 / 4) * ‖μ‖)⁻¹ ≤ a ≤ 1` for
`Complex.schwarzExtremalTwoDeriv a` when `μ` is nonnegative real. -/
theorem norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv_eq_bound {a : ℝ} {μ : ℂ}
    (ha0 : (1 + (3 / 4 : ℝ) * ‖μ‖)⁻¹ ≤ a) (ha1 : a ≤ 1) (hμ_im : μ.im = 0)
    (hμ_re : 0 ≤ μ.re) :
    ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 3 -
        μ * taylorCoeffZero (schwarzExtremalTwoDeriv a) 1 *
          taylorCoeffZero (schwarzExtremalTwoDeriv a) 2‖ =
      if ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ ≤ (1 + (3 / 4 : ℝ) * ‖μ‖)⁻¹ then
        (1 / 48 : ℝ) * (1 + ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖) *
          (9 * ‖μ‖ ^ 2 * ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ ^ 2 -
            16 * ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ + 16)
      else
        (1 / 3 + 1 / 2 * ‖μ‖) * ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ *
          (1 - ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ ^ 2) := by
  have hm_pos : 0 < 1 + (3 / 4 : ℝ) * ‖μ‖ := by positivity
  have ha_nonneg : 0 ≤ a := (inv_pos.mpr hm_pos).le.trans ha0
  rw [norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv ha_nonneg ha1 hμ_im hμ_re,
    norm_taylorCoeffZero_schwarzExtremalTwoDeriv_one ha_nonneg ha1]
  split_ifs with hle
  · have ha_eq : a = (1 + (3 / 4 : ℝ) * ‖μ‖)⁻¹ := le_antisymm hle ha0
    have hm_eq : (3 / 4 : ℝ) * ‖μ‖ * a = 1 - a := by
      have h1 : a * (1 + (3 / 4 : ℝ) * ‖μ‖) = 1 := by
        rw [ha_eq]
        exact inv_mul_cancel₀ hm_pos.ne'
      linarith
    have h9 : 9 * ‖μ‖ ^ 2 * a ^ 2 = 16 * (1 - a) ^ 2 := by
      calc 9 * ‖μ‖ ^ 2 * a ^ 2 = 16 * ((3 / 4 : ℝ) * ‖μ‖ * a) ^ 2 := by ring
        _ = 16 * (1 - a) ^ 2 := by rw [hm_eq]
    calc (1 / 3 + 1 / 2 * ‖μ‖) * a * (1 - a ^ 2)
        = (1 / 3 : ℝ) * (a + 2 * ((3 / 4 : ℝ) * ‖μ‖ * a)) * (1 - a ^ 2) := by ring
      _ = (1 / 3 : ℝ) * (2 - a) * (1 - a ^ 2) := by rw [hm_eq]; ring
      _ = (1 / 48 : ℝ) * (1 + a) * (16 * (1 - a) ^ 2 - 16 * a + 16) := by ring
      _ = (1 / 48 : ℝ) * (1 + a) * (9 * ‖μ‖ ^ 2 * a ^ 2 - 16 * a + 16) := by rw [h9]
  · rfl

/-- Exact modulus `‖c₃ - c₁ * c₂‖` for `Complex.schwarzExtremalTwoDeriv a` when `0 ≤ a ≤ 1`. -/
theorem norm_taylorCoeffZero_three_sub_mul_schwarzExtremalTwoDeriv {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 3 -
        taylorCoeffZero (schwarzExtremalTwoDeriv a) 1 *
          taylorCoeffZero (schwarzExtremalTwoDeriv a) 2‖ =
      (5 / 6 : ℝ) * a * (1 - a ^ 2) := by
  have h := norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv ha0 ha1
    (μ := (1 : ℂ)) (by norm_num) (by norm_num)
  have h56 : (1 / 3 + 1 / 2 * ‖(1 : ℂ)‖ : ℝ) = 5 / 6 := by norm_num
  rw [one_mul, h56] at h
  exact h

/-- Exact piecewise-bound sharpness on `4 / 7 ≤ a ≤ 1` for `Complex.schwarzExtremalTwoDeriv a`
and `‖c₃ - c₁ * c₂‖`. -/
theorem norm_taylorCoeffZero_three_sub_mul_schwarzExtremalTwoDeriv_eq_bound {a : ℝ}
    (ha0 : 4 / 7 ≤ a) (ha1 : a ≤ 1) :
    ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 3 -
        taylorCoeffZero (schwarzExtremalTwoDeriv a) 1 *
          taylorCoeffZero (schwarzExtremalTwoDeriv a) 2‖ =
      if ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ ≤ 4 / 7 then
        (1 / 48 : ℝ) * (1 + ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖) *
          (9 * ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ ^ 2 -
            16 * ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ + 16)
      else
        (5 / 6 : ℝ) * ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ *
          (1 - ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ ^ 2) := by
  have h7 : (1 + (3 / 4 : ℝ) * ‖(1 : ℂ)‖)⁻¹ = 4 / 7 := by norm_num
  have h := norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv_eq_bound
    (μ := (1 : ℂ)) (h7 ▸ ha0) ha1 (by norm_num) (by norm_num)
  rw [one_mul, h7, norm_one, one_pow, mul_one] at h
  refine h.trans ?_
  split_ifs <;> ring

/-- Exact modulus `‖c₃ - 2 * c₁ * c₂‖` for `Complex.schwarzExtremalTwoDeriv a` when `0 ≤ a ≤ 1`.
-/
theorem norm_taylorCoeffZero_three_sub_two_mul_schwarzExtremalTwoDeriv {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 3 -
        2 * taylorCoeffZero (schwarzExtremalTwoDeriv a) 1 *
          taylorCoeffZero (schwarzExtremalTwoDeriv a) 2‖ =
      (4 / 3 : ℝ) * a * (1 - a ^ 2) := by
  have h := norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv ha0 ha1
    (μ := (2 : ℂ)) (by norm_num) (by norm_num)
  have h43 : (1 / 3 + 1 / 2 * ‖(2 : ℂ)‖ : ℝ) = 4 / 3 := by norm_num
  rw [h43] at h
  exact h

/-- Exact piecewise-bound sharpness on `2 / 5 ≤ a ≤ 1` for `Complex.schwarzExtremalTwoDeriv a`
and `‖c₃ - 2 * c₁ * c₂‖`. -/
theorem norm_taylorCoeffZero_three_sub_two_mul_schwarzExtremalTwoDeriv_eq_bound {a : ℝ}
    (ha0 : 2 / 5 ≤ a) (ha1 : a ≤ 1) :
    ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 3 -
        2 * taylorCoeffZero (schwarzExtremalTwoDeriv a) 1 *
          taylorCoeffZero (schwarzExtremalTwoDeriv a) 2‖ =
      if ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ ≤ 2 / 5 then
        (1 / 12 : ℝ) * (1 + ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖) *
          (9 * ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ ^ 2 -
            4 * ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ + 4)
      else
        (4 / 3 : ℝ) * ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ *
          (1 - ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1‖ ^ 2) := by
  have h25 : (1 + (3 / 4 : ℝ) * ‖(2 : ℂ)‖)⁻¹ = 2 / 5 := by norm_num
  have h := norm_taylorCoeffZero_three_sub_mul_const_schwarzExtremalTwoDeriv_eq_bound
    (μ := (2 : ℂ)) (h25 ▸ ha0) ha1 (by norm_num) (by norm_num)
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h25, hnorm2] at h
  refine h.trans ?_
  split_ifs <;> ring

end ThreeSubMul

/-! ### Global bounds for $|c_3 - c_1 c_2|$ on $\mathcal{B}'_0$ and $\mathcal{B}_0$ -/

section GlobalThreeSubMul

/-- Global bound `‖c₃ - c₁ * c₂‖ ≤ 1 / 3` on the class $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`). -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_three_sub_mul_le_one_third {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 3 - taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ ≤ 1 / 3 := by
  let x : ℝ := ‖taylorCoeffZero ω 1‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := hω.norm_taylorCoeffZero_one_le
  have hle := hω.norm_taylorCoeffZero_three_sub_mul_le
  change _ ≤ if x ≤ 4 / 7 then _ else _ at hle
  split_ifs at hle with hcase
  · have hdiff : (1 / 3 : ℝ) - (1 / 48 : ℝ) * (1 + x) * (9 * x ^ 2 - 16 * x + 16) =
        x ^ 2 * (7 - 9 * x) / 48 := by ring
    have hnonneg : 0 ≤ x ^ 2 * (7 - 9 * x) / 48 := by
      have h7 : 0 ≤ 7 - 9 * x := by linarith
      positivity
    linarith
  · have hprod_nonneg : 0 ≤ (5 / 6 : ℝ) * x * (1 - x ^ 2) := by
      have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
      exact mul_nonneg (mul_nonneg (by norm_num) hx0) hx2
    have hid : 4 - 27 * x ^ 2 * (1 - x ^ 2) ^ 2 = (1 - 3 * x ^ 2) ^ 2 * (4 - 3 * x ^ 2) := by ring
    have hrhs : 0 ≤ (1 - 3 * x ^ 2) ^ 2 * (4 - 3 * x ^ 2) := by
      have h4 : 0 ≤ 4 - 3 * x ^ 2 := by nlinarith
      exact mul_nonneg (sq_nonneg _) h4
    have hsq : ((5 / 6 : ℝ) * x * (1 - x ^ 2)) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- Global bound `‖c₃ - c₁ * c₂‖ ≤ 1` on the Schwarz class $\mathcal{B}_0$
(`Complex.IsSchwarzMap`). -/
theorem IsSchwarzMap.norm_taylorCoeffZero_three_sub_mul_le_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 3 - taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ ≤ 1 := by
  let a : ℝ := ‖taylorCoeffZero ω 1‖
  let y : ℝ := ‖taylorCoeffZero ω 2‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := IsSchwarzMap.norm_taylorCoeffZero_one_le hω
  have ha_pos : 0 < 1 + a := by linarith
  have htri : ‖taylorCoeffZero ω 3 - taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ ≤
      ‖taylorCoeffZero ω 3‖ + a * y := by
    calc ‖taylorCoeffZero ω 3 - taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖
        ≤ ‖taylorCoeffZero ω 3‖ + ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ := norm_sub_le _ _
      _ = ‖taylorCoeffZero ω 3‖ + a * y := by rw [norm_mul]
  have h3 : ‖taylorCoeffZero ω 3‖ ≤ 1 - a ^ 2 - y ^ 2 / (1 + a) :=
    IsSchwarzMap.norm_taylorCoeffZero_three_le hω
  have hid : (1 + a) * (1 - (1 - a ^ 2 - y ^ 2 / (1 + a) + a * y)) =
      (y - a * (1 + a) / 2) ^ 2 + a ^ 2 * (1 + a) * (3 - a) / 4 := by
    field_simp [ha_pos.ne']
    ring
  have hrhs_nonneg : 0 ≤ (y - a * (1 + a) / 2) ^ 2 + a ^ 2 * (1 + a) * (3 - a) / 4 := by
    have h3a : 0 ≤ 3 - a := by linarith
    positivity
  have hprod_nonneg : 0 ≤ (1 + a) * (1 - (1 - a ^ 2 - y ^ 2 / (1 + a) + a * y)) := by linarith
  have hle1 : 1 - a ^ 2 - y ^ 2 / (1 + a) + a * y ≤ 1 := by nlinarith
  linarith

/-- The cubic monomial `z ↦ z ^ 3` belongs to the Schwarz class `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_z_cube : IsSchwarzMap (fun z : ℂ ↦ z ^ 3) := by
  refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow 3, fun z hz ↦ ?_, by simp⟩
  rw [_root_.mem_ball_zero_iff, norm_pow]
  have hz1 : ‖z‖ < 1 := _root_.mem_ball_zero_iff.mp hz
  exact pow_lt_one₀ (norm_nonneg z) hz1 (by decide)

/-- Sharpness witness for `Complex.IsSchwarzMap.norm_taylorCoeffZero_three_sub_mul_le_one`:
the monomial `z ↦ z ^ 3` achieves `‖c₃ - c₁ * c₂‖ = 1`. -/
theorem norm_taylorCoeffZero_three_sub_mul_z_cube :
    ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 3 -
        taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 1 * taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 2‖ = 1 := by
  rw [taylorCoeffZero_pow_id 3 3, taylorCoeffZero_pow_id 3 1, taylorCoeffZero_pow_id 3 2]
  norm_num

end GlobalThreeSubMul

/-! ### Bounds on $|c_1 c_3 - \mu c_2^2|$ and $|c_1 c_3 - c_2^2|$ -/

section OneMulThreeSubSq

/-- Piecewise upper bound for `‖c₁ * c₃ - μ * c₂ ^ 2‖` on the class $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`) for arbitrary `μ : ℂ`. -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_mul_sq_le {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) (μ : ℂ) :
    ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3 - μ * taylorCoeffZero ω 2 ^ 2‖ ≤
      if ‖μ‖ ≤ (4 / 3 : ℝ) * (‖taylorCoeffZero ω 1‖ / (1 + ‖taylorCoeffZero ω 1‖)) then
        (1 / 3 : ℝ) * ‖taylorCoeffZero ω 1‖ * (1 - ‖taylorCoeffZero ω 1‖ ^ 2)
      else
        (1 / 12 : ℝ) * (3 * ‖μ‖ + 2 * (2 - 3 * ‖μ‖) * ‖taylorCoeffZero ω 1‖ ^ 2 -
          (4 - 3 * ‖μ‖) * ‖taylorCoeffZero ω 1‖ ^ 4) := by
  let x : ℝ := ‖taylorCoeffZero ω 1‖
  let y : ℝ := ‖taylorCoeffZero ω 2‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := hω.norm_taylorCoeffZero_one_le
  have hx_pos : 0 < 1 + x := by linarith
  have hy0 : 0 ≤ y := norm_nonneg _
  have hyb : y ≤ (1 - x ^ 2) / 2 := hω.norm_taylorCoeffZero_two_le
  have htri : ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3 - μ * taylorCoeffZero ω 2 ^ 2‖ ≤
      x * ‖taylorCoeffZero ω 3‖ + ‖μ‖ * y ^ 2 := by
    calc ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3 - μ * taylorCoeffZero ω 2 ^ 2‖
        ≤ ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3‖ + ‖μ * taylorCoeffZero ω 2 ^ 2‖ :=
          norm_sub_le _ _
      _ = x * ‖taylorCoeffZero ω 3‖ + ‖μ‖ * y ^ 2 := by rw [norm_mul, norm_mul, norm_pow]
  have h3 := hω.norm_taylorCoeffZero_three_le
  have hstep : x * ‖taylorCoeffZero ω 3‖ + ‖μ‖ * y ^ 2 ≤
      (1 / 3 : ℝ) * x * (1 - x ^ 2) + (‖μ‖ - (4 / 3 : ℝ) * (x / (1 + x))) * y ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h3 hx0
    have heq : x * ((1 - x ^ 2 - 4 * y ^ 2 / (1 + x)) / 3) + ‖μ‖ * y ^ 2 =
        (1 / 3 : ℝ) * x * (1 - x ^ 2) + (‖μ‖ - (4 / 3 : ℝ) * (x / (1 + x))) * y ^ 2 := by
      field_simp [hx_pos.ne']
      ring
    linarith
  refine htri.trans (hstep.trans ?_)
  split_ifs with hcase
  · have hnonpos : (‖μ‖ - (4 / 3 : ℝ) * (x / (1 + x))) * y ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcase) (sq_nonneg y)
    linarith
  · have hpos : 0 ≤ ‖μ‖ - (4 / 3 : ℝ) * (x / (1 + x)) := sub_nonneg.mpr (le_of_not_ge hcase)
    have hy_sq : y ^ 2 ≤ ((1 - x ^ 2) / 2) ^ 2 :=
      pow_le_pow_left₀ hy0 hyb 2
    have hmul := mul_le_mul_of_nonneg_left hy_sq hpos
    have hid : (1 / 3 : ℝ) * x * (1 - x ^ 2) +
          (‖μ‖ - (4 / 3 : ℝ) * (x / (1 + x))) * ((1 - x ^ 2) / 2) ^ 2 =
        (1 / 12 : ℝ) * (3 * ‖μ‖ + 2 * (2 - 3 * ‖μ‖) * x ^ 2 - (4 - 3 * ‖μ‖) * x ^ 4) := by
      field_simp [hx_pos.ne']
      ring
    linarith

/-- Sharp upper bound for `‖c₁ * c₃ - c₂ ^ 2‖` on the class $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`). -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3 - taylorCoeffZero ω 2 ^ 2‖ ≤
      (1 / 12 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) * (3 + ‖taylorCoeffZero ω 1‖ ^ 2) := by
  let x : ℝ := ‖taylorCoeffZero ω 1‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := hω.norm_taylorCoeffZero_one_le
  have hx_pos : 0 < 1 + x := by linarith
  have hnot : ¬ (1 : ℝ) ≤ (4 / 3 : ℝ) * (x / (1 + x)) := by
    rw [not_le, ← sub_pos]
    have heq : 1 - (4 / 3 : ℝ) * (x / (1 + x)) = (3 - x) / (3 * (1 + x)) := by
      field_simp [hx_pos.ne']
      ring
    rw [heq]
    exact div_pos (by linarith) (by positivity)
  have h := hω.norm_taylorCoeffZero_one_mul_three_sub_mul_sq_le 1
  rw [one_mul, norm_one] at h
  split_ifs at h with hc
  · exact absurd hc hnot
  · refine h.trans_eq ?_
    ring

/-- Sharpness witness for `Complex.IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le`:
`Complex.schwarzExtremalTwoDeriv a` achieves equality for every `0 ≤ a ≤ 1`. -/
theorem norm_taylorCoeffZero_one_mul_three_sub_sq_schwarzExtremalTwoDeriv {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    ‖taylorCoeffZero (schwarzExtremalTwoDeriv a) 1 *
          taylorCoeffZero (schwarzExtremalTwoDeriv a) 3 -
        taylorCoeffZero (schwarzExtremalTwoDeriv a) 2 ^ 2‖ =
      (1 / 12 : ℝ) * (1 - a ^ 2) * (3 + a ^ 2) := by
  have ha : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  rw [taylorCoeffZero_schwarzExtremalTwoDeriv_one ha,
    taylorCoeffZero_schwarzExtremalTwoDeriv_three ha,
    taylorCoeffZero_schwarzExtremalTwoDeriv_two ha]
  have hval : (a : ℂ) * (-(a : ℂ) * (1 - (a : ℂ) ^ 2) / 3) - ((1 - (a : ℂ) ^ 2) / 2) ^ 2 =
      ((-((1 / 12 : ℝ) * (1 - a ^ 2) * (3 + a ^ 2)) : ℝ) : ℂ) := by
    push_cast
    ring
  have hnonneg : 0 ≤ (1 / 12 : ℝ) * (1 - a ^ 2) * (3 + a ^ 2) := by
    have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h3 : 0 ≤ 3 + a ^ 2 := by positivity
    positivity
  rw [hval, Complex.norm_real, norm_neg, Real.norm_of_nonneg hnonneg]

/-- Expanded polynomial form of `‖c₁ * c₃ - c₂ ^ 2‖` on $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`). -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le_poly {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3 - taylorCoeffZero ω 2 ^ 2‖ ≤
      (1 / 12 : ℝ) * (3 - 2 * ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 1‖ ^ 4) := by
  refine hω.norm_taylorCoeffZero_one_mul_three_sub_sq_le.trans_eq ?_
  ring

/-- Global sharp bound `‖c₁ * c₃ - c₂ ^ 2‖ ≤ 1 / 4` on $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`). -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_one_mul_three_sub_sq_le_quarter {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3 - taylorCoeffZero ω 2 ^ 2‖ ≤ 1 / 4 := by
  have h := hω.norm_taylorCoeffZero_one_mul_three_sub_sq_le_poly
  have h2 : 0 ≤ ‖taylorCoeffZero ω 1‖ ^ 2 := sq_nonneg _
  have h4 : 0 ≤ ‖taylorCoeffZero ω 1‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
  linarith

/-- Sharpness witness for the `1 / 4` bound on `‖c₁ * c₃ - c₂ ^ 2‖` using
`Complex.schwarzExtremalTwoDeriv 0`. -/
theorem norm_taylorCoeffZero_one_mul_three_sub_sq_schwarzExtremalTwoDeriv_zero :
    ‖taylorCoeffZero (schwarzExtremalTwoDeriv 0) 1 *
          taylorCoeffZero (schwarzExtremalTwoDeriv 0) 3 -
        taylorCoeffZero (schwarzExtremalTwoDeriv 0) 2 ^ 2‖ = 1 / 4 :=
  (norm_taylorCoeffZero_one_mul_three_sub_sq_schwarzExtremalTwoDeriv
    (a := 0) le_rfl zero_le_one).trans (by norm_num)

/-- Sharpness witness for the `1 / 4` bound on `‖c₁ * c₃ - c₂ ^ 2‖` using `z ↦ z ^ 2 / 2`. -/
theorem norm_taylorCoeffZero_one_mul_three_sub_sq_half_sq :
    ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 1 *
          taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 3 -
        taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 2 ^ 2‖ = 1 / 4 := by
  have heq : ∀ n : ℕ,
      taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) n = taylorCoeffZero (schwarzExtremalTwoDeriv 0) n :=
    fun n ↦ taylorCoeffZero_congr_ball eqOn_schwarzExtremalTwoDeriv_zero.symm n
  rw [heq 1, heq 3, heq 2]
  exact norm_taylorCoeffZero_one_mul_three_sub_sq_schwarzExtremalTwoDeriv_zero

end OneMulThreeSubSq

/-! ### Sharp bound on $|c_4 - c_2^2|$ -/

section FourSubSq

/-- Sharp upper bound for `‖c₄ - c₂ ^ 2‖` on the class $\mathcal{B}'_0$
(`Complex.IsSchwarzDerivMap`). -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_four_sub_sq_le {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 4 - taylorCoeffZero ω 2 ^ 2‖ ≤
      (1 / 4 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
  have htri : ‖taylorCoeffZero ω 4 - taylorCoeffZero ω 2 ^ 2‖ ≤
      ‖taylorCoeffZero ω 4‖ + ‖taylorCoeffZero ω 2‖ ^ 2 := by
    calc ‖taylorCoeffZero ω 4 - taylorCoeffZero ω 2 ^ 2‖
        ≤ ‖taylorCoeffZero ω 4‖ + ‖taylorCoeffZero ω 2 ^ 2‖ := norm_sub_le _ _
      _ = ‖taylorCoeffZero ω 4‖ + ‖taylorCoeffZero ω 2‖ ^ 2 := by rw [norm_pow]
  have h4 := hω.norm_taylorCoeffZero_four_le
  linarith

/-- First Taylor coefficient modulus of `Complex.schwarzExtremalThreeDeriv a` for `0 ≤ a ≤ 1`. -/
theorem norm_taylorCoeffZero_schwarzExtremalThreeDeriv_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖taylorCoeffZero (schwarzExtremalThreeDeriv a) 1‖ = a := by
  have ha : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  rw [taylorCoeffZero_schwarzExtremalThreeDeriv_one ha, Complex.norm_real, Real.norm_of_nonneg ha0]

/-- Sharpness witness for `Complex.IsSchwarzDerivMap.norm_taylorCoeffZero_four_sub_sq_le`:
`Complex.schwarzExtremalThreeDeriv a` achieves equality for every `0 ≤ a ≤ 1`. -/
theorem norm_taylorCoeffZero_four_sub_sq_schwarzExtremalThreeDeriv {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    ‖taylorCoeffZero (schwarzExtremalThreeDeriv a) 4 -
        taylorCoeffZero (schwarzExtremalThreeDeriv a) 2 ^ 2‖ =
      (1 / 4 : ℝ) * (1 - a ^ 2) := by
  have ha : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  rw [taylorCoeffZero_schwarzExtremalThreeDeriv_four ha,
    taylorCoeffZero_schwarzExtremalThreeDeriv_two ha]
  have hval : (1 - (a : ℂ) ^ 2) / 4 - (0 : ℂ) ^ 2 = (((1 / 4 : ℝ) * (1 - a ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * (1 - a ^ 2) := by nlinarith
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]

end FourSubSq

end Papers.arxiv_2311_06277
